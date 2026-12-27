import A128036

/-! An executable witness. Build A128036.olean and set LEAN_PATH to its directory.
Example: lean --run Generate.lean 21
Only the function generate is the formal witness. The CLI prints its rows.
-/
namespace OddTernary

def substitute : Code → Code
  | (_ :: t) :: C => patch.map (fun w => w ++ t) ++ C.map stretch
  | _ => []

def initial : Nat → Code
  | 0 => [[]]
  | 1 => [[0],[1],[2]]
  | 2 => [[0,0],[1,0],[2,0]]
  | 3 => [[0,0,0],[0,0,1],[1,1,2],[1,2,2]]
  | 4 => Small.tetra
  | 5 => Small.tetra.map (List.cons 0)
  | 6 => List.replicate 6 0 :: tail6
  | 7 => List.replicate 7 0 :: tail7
  | 8 => List.replicate 8 0 :: tail8
  | 9 => substitute [[0],[1],[2]]
  | 10 => substitute [[0,0],[1,0],[2,0]]
  | 11 => List.replicate 11 0 :: tail11
  | 12 => List.replicate 12 0 :: tail12
  | 13 => List.replicate 13 0 :: tail13
  | _ => []

def generate (n : Nat) : Code :=
  if n < 14 then initial n else substitute (generate (n-8))
termination_by n
decreasing_by omega

def startsZero : Code → Bool
  | (x :: _) :: _ => x == 0
  | _ => false

def Correct (n : Nat) (C : Code) : Prop :=
  Valid n C ∧ C.length = exactSize n ∧ (n = 0 ∨ startsZero C = true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem initial_ok : ∀ i : Fin 14, Correct i.val (initial i.val) := by
  unfold Correct Valid
  decide +kernel

theorem sub_ok {n : Nat} {C : Code} (h : 6 ≤ n) (hc : Correct n C) :
    Correct (n+8) (substitute C) := by
  obtain ⟨hv,hl,hz⟩ := hc
  have z := hz.resolve_left (by omega)
  match C with
  | [] => contradiction
  | [] :: _ => contradiction
  | (x :: t) :: rest =>
    simp [startsZero] at z
    subst x
    refine ⟨splice patch_ok hv, ?_, .inr rfl⟩
    rw [substitute,List.length_append,List.length_map,List.length_map,
      show patch.length = 17 by rfl]
    rw [List.length_cons] at hl
    simp only [exactSize,if_neg (by omega : n ≠ 3),if_neg (by omega : n ≠ 5),
      if_neg (by omega : n+8 ≠ 3),if_neg (by omega : n+8 ≠ 5),bound] at hl ⊢
    split at hl <;> split <;> omega

theorem generate_ok (n : Nat) : Correct n (generate n) := by
  rw [generate]
  split
  · rename_i h
    exact initial_ok ⟨n,h⟩
  · have hs := sub_ok (n:=n-8) (by omega) (generate_ok (n-8))
    rwa [show n-8+8 = n by omega] at hs
termination_by n
decreasing_by omega

theorem optimal_output (n : Nat) : Valid n (generate n) ∧
    (generate n).length = exactSize n ∧ ∀ C, Valid n C → C.length ≤ (generate n).length := by
  have h := generate_ok n
  refine ⟨h.1,h.2.1,?_⟩
  intro C hc
  rw [h.2.1]
  exact (classification n _).mp (list_to_indexed hc rfl)

end OddTernary

def main (args : List String) : IO Unit := do
  for a in args do
    let some n := a.toNat? | throw (IO.userError "expected a natural number")
    let rows := OddTernary.generate n
    IO.println s!"# n={n} size={rows.length}"
    for row in rows do
      IO.println (String.join (row.map fun x => toString x.val))
