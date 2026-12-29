/-!
Tóm tắt `results/build.log` thành `results/summary.md` và `results/summary.csv`.

    lake env lean --run scripts/Report.lean <mã thoát build> <mã thoát audit> [các module]
-/

def standard : List String := ["propext", "Classical.choice", "Quot.sound"]

def pad (n : Nat) (s : String) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')

def trimS (s : String) : String := s.trimAscii.toString

/-- Các tên trong `#print axioms` và danh sách tiên đề của chúng. -/
def parseAxioms (log : String) : List (String × List String) := Id.run do
  let flat := " ".intercalate (((log.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (· ≠ ""))
  let mut out := []
  for (sep, hasList) in [("' depends on axioms: [", true), ("' does not depend on any axioms", false)] do
    let parts := flat.splitOn sep
    for (a, b) in parts.zip (parts.drop 1) do
      let name := ((" " ++ a).splitOn " '").getLast!
      let ax := if hasList then ((b.splitOn "]").head!.splitOn ",").map trimS |>.filter (· ≠ "") else []
      out := (name, ax) :: out
  return out

/-- Dòng `Built KQ… (12s)` hoặc `Replayed KQ…`. -/
def parseBuilt (line : String) : Option (String × String) :=
  let ws := (line.splitOn " ").filter (· ≠ "")
  match ws.dropWhile (fun w => w ≠ "Built" && w ≠ "Replayed") with
  | _ :: m :: rest => if m.startsWith "KQ" then
      some (m, ((" ".intercalate rest).replace "(" "").replace ")" "") else none
  | _ => none

def main (args : List String) : IO UInt32 := do
  let ok := args.take 2 == ["0", "0"]
  let only := args.drop 2
  let log ← IO.FS.readFile "results/build.log"
  let lines := log.splitOn "\n"
  let axs := parseAxioms log
  let built := lines.filterMap parseBuilt
  let mods := ((← IO.FS.lines "lakefile.toml").toList.map trimS).filterMap fun l =>
    if l.startsWith "\"KQ" then (l.splitOn "\"")[1]? else none
  let mut rows : List (String × String × String × String) := []
  let mut bad := 0
  for m in mods do
    let src ← IO.FS.lines (System.FilePath.mk (m ++ ".lean"))
    let asked := src.toList.filterMap fun l =>
      if l.startsWith "#print axioms " then some (trimS (l.replace "#print axioms " "")) else none
    let got := asked.filter fun n => axs.any fun (k, _) => k == n || k.endsWith ("." ++ n)
    let err := lines.any fun l => l.startsWith "error: " && (l.splitOn (m ++ ".lean")).length > 1
    let hit := built.find? (·.1 == m)
    -- Khi chạy lại, `lake` không in dòng nào cho file không đổi và không có thông báo; mã thoát 0 nghĩa là đã biên dịch.
    let cached := args.head? == some "0" && only.isEmpty
    let mut state := if err then "ERROR" else if hit.isSome || cached then "OK" else "not built"
    if state == "ERROR" || (state == "not built" && only.isEmpty) then bad := bad + 1
    if state == "OK" && got.length < asked.length then
      state := "MISSING REPORT"; bad := bad + 1
    rows := rows ++ [(m, state, (hit.map (·.2)).getD "", s!"{got.length}/{asked.length}")]
  let extra := axs.filter fun (_, a) => a.any fun x => !standard.contains x
  let pass := ok && bad == 0 && extra.isEmpty && !axs.isEmpty
  let nOk := (rows.filter (·.2.1 == "OK")).length
  let head := s!"Files compiled : {nOk}/{rows.length}\n" ++
    s!"Main theorems  : {axs.length} reported, {extra.length} using non-standard axioms\n" ++
    s!"Audit          : {if args[1]? == some "0" then "pass" else "FAIL"}\n" ++
    s!"RESULT         : {if pass then "ALL PASSED" else "FAILED - see results/build.log"}"
  IO.FS.writeFile "results/summary.csv" ("file,status,time,theorems_reported\n" ++
    String.join (rows.map fun (a, b, c, d) => s!"{a},{b},{c},{d}\n"))
  IO.FS.writeFile "results/summary.md" ("```\n" ++ head ++
    "\n```\n\n| File | Status | Time | Main theorems |\n|---|---|---|---|\n" ++
    String.join (rows.map fun (a, b, c, d) => s!"| {a} | {b} | {c} | {d} |\n"))
  for (a, b, c, d) in rows do
    IO.println s!"{pad 40 a}{pad 16 b}{pad 9 c}{d}"
  for (n, a) in extra do IO.println s!"NON-STANDARD AXIOMS: {n} {a}"
  IO.println ("\n" ++ head)
  return if pass then 0 else 1
