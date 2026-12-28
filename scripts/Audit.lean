import Lean
/-!
Đọc trực tiếp các file `.olean` và kiểm mọi khai báo: không có tiên đề tự thêm, không `sorry`,
không `native_decide`. Không cần nạp Mathlib.

    lake env lean --run scripts/Audit.lean .lake/build/lib/lean/KQ*.olean
-/
open Lean

def forbidden : List String :=
  ["sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"]

unsafe def main (args : List String) : IO UInt32 := do
  let mut consts := 0
  let mut thms := 0
  let mut bad := 0
  for a in args do
    let (d, _) ← readModuleData a
    for c in d.constants do
      consts := consts + 1
      if c matches .thmInfo _ then thms := thms + 1
      if c matches .axiomInfo _ then
        bad := bad + 1; IO.println s!"AXIOM  {a}: {c.name}"
      for n in c.getUsedConstantsAsSet.toList do
        if forbidden.contains n.toString || (n.toString.splitOn "_native").length > 1 then
          bad := bad + 1; IO.println s!"BAD    {a}: {c.name} uses {n}"
  IO.println s!"files={args.length} declarations={consts} theorems={thms} problems={bad}"
  return if bad == 0 && args.length > 0 then 0 else 1
