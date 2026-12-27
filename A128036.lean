import Std

/-!
# Odd Hamming distances in the ternary cube (OEIS A128036)
Lean 4.26.0, standard library only.

The conjecture of Francisco J. Muñoz as recorded in OEIS A128036, revision 29:
for all n ≥ 6 the upper bound is attained. See `exact_maximum` below.
A code is a list in arbitrary order. Repetition is impossible since d(x,x)=0.
Main entry points:
* OddTernary.munoz          indexed families, exactly the binomial formula
* OddTernary.classification all n and m, including dimensions 3 and 5
* OddTernary.Pauli.full_size  Sarkar and van den Berg, arXiv:1909.08123, p. 14

Problem source: https://oeis.org/A128036 (revision 29, 2026-12-25).
Upper bound: F. J. Muñoz, https://oeis.org/A128036/a128036_1.txt.
The implementation uses pair elimination for the signed sum. The lower-bound
construction is the nine-coordinate substitution proved below.
-/
namespace OddTernary

abbrev Letter := Fin 3
abbrev Word := List Letter
abbrev Code := List Word

/-- For equal lengths this counts exactly the mismatched positions. -/
def dist : Word → Word → Nat
  | a :: x, b :: y => (if a = b then 0 else 1) + dist x y
  | _, _ => 0

def Valid (n : Nat) (C : Code) : Prop :=
  (∀ x ∈ C, x.length = n) ∧ C.Pairwise (fun x y => dist x y % 2 = 1)

def bound (n : Nat) : Nat := if n % 4 < 2 then 2*n+1 else 2*n-1

theorem dist_self (x : Word) : dist x x = 0 := by
  induction x <;> simp [dist, *]

theorem dist_symm (x y : Word) : dist x y = dist y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => simp [dist, ih y, eq_comm]

theorem Valid.nodup {n : Nat} {C : Code} (h : Valid n C) : C.Nodup := by
  apply h.2.imp
  intro a b hab e
  subst b
  simp [dist_self] at hab

theorem dist_append {x y : Word} (h : x.length = y.length) (a b : Word) :
    dist (x ++ a) (y ++ b) = dist x y + dist a b := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [dist]
  | cons c x ih =>
    cases y with
    | nil => simp at h
    | cons d y =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [dist, ih h, Nat.add_assoc]

/-- The distinguished row has first letter zero. -/
def Seed (n m : Nat) : Prop :=
  ∃ (t : Word) (C : Code), Valid n ((0 :: t) :: C) ∧ C.length + 1 = m

def flat (a : Letter) : Word := List.replicate 9 a

def stretch : Word → Word
  | [] => []
  | a :: x => flat a ++ x

theorem flat_length (a : Letter) : (flat a).length = 9 := by simp [flat]

theorem flat_parity (a b : Letter) :
    dist (flat a) (flat b) % 2 = if a = b then 0 else 1 := by
  by_cases h : a = b <;> simp [flat, List.replicate_succ, dist, h]

theorem stretch_length {n : Nat} {x : Word} (h : x.length = n) (hn : 0 < n) :
    (stretch x).length = n+8 := by
  cases x with
  | nil => simp at h; omega
  | cons a x => simp [stretch, flat_length]; simp at h; omega

theorem stretch_parity (x y : Word) :
    dist (stretch x) (stretch y) % 2 = dist x y % 2 := by
  cases x with
  | nil => simp [stretch, dist]
  | cons a x =>
    cases y with
    | nil => simp [stretch, dist]
    | cons b y =>
      rw [stretch, stretch, dist_append ((flat_length a).trans (flat_length b).symm),
        Nat.add_mod, flat_parity, dist]
      split <;> omega

def Block (B : Code) : Prop :=
  (∀ w ∈ B, w.length = 9 ∧
    ∀ a : Letter, dist w (flat a) % 2 = if a = 0 then 0 else 1) ∧
  B.Pairwise (fun w z => dist w z % 2 = 1)

theorem cross {B : Code} (h : Block B) {w : Word} (hw : w ∈ B)
    (t y : Word) : dist (w ++ t) (stretch y) % 2 = dist (0 :: t) y % 2 := by
  cases y with
  | nil => simp [stretch, dist]
  | cons a y =>
    rw [stretch, dist_append ((h.1 w hw).1.trans (flat_length a).symm),
      Nat.add_mod, (h.1 w hw).2 a, dist]
    simp only [show (0 : Letter) = a ↔ a = 0 from eq_comm]
    split <;> omega

theorem splice {n : Nat} {B C : Code} {t : Word}
    (hb : Block B) (hc : Valid n ((0 :: t) :: C)) :
    Valid (n+8) (B.map (fun w => w ++ t) ++ C.map stretch) := by
  obtain ⟨hl, hp⟩ := hc
  rw [List.forall_mem_cons, List.length_cons] at hl
  rw [List.pairwise_cons] at hp
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hw | hy
    · obtain ⟨w,hw1,rfl⟩ := List.mem_map.mp hw
      rw [List.length_append, (hb.1 w hw1).1]
      omega
    · obtain ⟨y,hy1,rfl⟩ := List.mem_map.mp hy
      exact stretch_length (hl.2 y hy1) (by omega)
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨hb.2.imp_of_mem ?_, hp.2.imp ?_, ?_⟩
    · intro a b ha hbr hab
      rw [dist_append ((hb.1 _ ha).1.trans (hb.1 _ hbr).1.symm), dist_self, Nat.add_zero]
      exact hab
    · intro a b hab
      rwa [stretch_parity]
    · intro a ha b hbr
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hbr
      rw [cross hb hw]
      exact hp.1 y hy

/-! ## Finite designs and induction by eight
Every finite check is kernel reduction. The block below can be obtained from the
cyclic 9-code in the accompanying note by normalizing two disjoint rows.
-/
def patchTail : Code :=
  [ [0,1,0,0,2,2,2,1,2],
    [0,1,1,1,0,1,0,0,0],
    [0,1,1,2,0,0,2,1,1],
    [0,2,2,1,0,2,2,1,0],
    [1,0,1,2,2,0,2,2,0],
    [1,1,0,1,2,2,0,0,1],
    [1,1,0,2,2,1,1,2,2],
    [1,1,1,1,0,2,2,2,2],
    [1,1,1,2,1,0,0,0,2],
    [1,2,0,0,1,0,2,2,2],
    [1,2,1,0,0,1,1,0,2],
    [1,2,2,0,0,2,0,2,1],
    [2,0,0,0,0,2,2,2,0],
    [2,0,1,1,0,2,0,1,1],
    [2,0,2,1,0,1,2,0,2],
    [2,1,2,1,1,0,1,2,2] ]

def patch : Code := [0,0,1,1,1,2,1,2,0] :: patchTail

section Designs
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem patch_ok : Block patch := by
  unfold Block
  decide +kernel

theorem grow {n m : Nat} (h : Seed n m) : Seed (n+8) (m+16) := by
  obtain ⟨t,C,hv,hl⟩ := h
  refine ⟨[0,1,1,1,2,1,2,0] ++ t,
    patchTail.map (fun w => w ++ t) ++ C.map stretch, ?_, ?_⟩
  · simpa only [patch, List.map_cons, List.cons_append] using splice patch_ok hv
  rw [List.length_append, List.length_map, List.length_map,
    show patchTail.length = 16 by rfl]
  omega

/-- Rotate each consecutive complete block of k letters by i places.
The last incomplete block stays fixed. Fuel is the number of full blocks. -/
def turn (k i : Nat) : Nat → Word → Word
  | 0, x => x
  | t+1, x =>
    let a := x.take k
    a.drop i ++ a.take i ++ turn k i t (x.drop k)

def cycles (k : Nat) (xs : Code) : Code :=
  xs.flatMap fun x => (List.range k).map fun i => turn k i (x.length / k) x

def tail6 : Code :=
  cycles 5 [ [0,1,1,2,2,1],
    [0,2,2,1,1,2] ]

theorem start6 : Seed 6 11 := by
  refine ⟨List.replicate 5 0, tail6, ?_, ?_⟩
  · unfold Valid
    decide +kernel
  · decide +kernel

def tail7 : Code :=
  cycles 3 [ [0,0,0,0,1,2,1],
    [0,0,0,0,2,1,2],
    [0,1,2,1,1,1,0],
    [0,2,1,2,2,2,0] ]

theorem start7 : Seed 7 13 := by
  refine ⟨List.replicate 6 0, tail7, ?_, ?_⟩
  · unfold Valid
    decide +kernel
  · decide +kernel

def tail8 : Code :=
  [ [1,1,1,1,1,1,1,0],
    [2,2,2,2,2,2,2,0] ] ++ cycles 7 [ [0,0,0,1,1,1,2,1],
    [0,0,0,2,1,1,1,2] ]

theorem start8 : Seed 8 17 := by
  refine ⟨List.replicate 7 0, tail8, ?_, ?_⟩
  · unfold Valid
    decide +kernel
  · decide +kernel

def tail11 : Code :=
  cycles 5 [ [0,0,0,1,1,0,0,1,1,2,0],
    [0,0,0,1,2,2,0,0,1,0,1],
    [0,1,1,2,2,2,2,1,1,1,0],
    [0,2,1,2,2,2,0,1,2,2,2] ]

theorem start11 : Seed 11 21 := by
  refine ⟨List.replicate 10 0, tail11, ?_, ?_⟩
  · unfold Valid
    decide +kernel
  · decide +kernel

def tail12 : Code :=
  cycles 3 [ [0,0,0,0,0,0,0,0,1,0,1,2],
    [0,0,0,0,0,1,0,1,2,2,0,2],
    [0,0,0,0,1,2,1,1,0,1,1,1],
    [0,0,1,0,1,2,1,0,2,0,1,2],
    [0,2,2,0,2,2,0,2,0,1,2,0],
    [0,2,2,1,2,0,2,0,2,1,1,2],
    [0,2,2,1,2,1,2,1,0,0,1,1],
    [1,1,2,0,1,2,1,0,2,0,1,2] ]

theorem start12 : Seed 12 25 := by
  refine ⟨List.replicate 11 0, tail12, ?_, ?_⟩
  · unfold Valid
    decide +kernel
  · decide +kernel

def tail13 : Code :=
  cycles 13 [ [0,0,0,0,0,1,2,2,0,2,1,1,2],
    [0,1,0,1,1,2,1,2,1,1,2,2,2] ]

theorem start13 : Seed 13 27 := by
  refine ⟨List.replicate 12 0, tail13, ?_, ?_⟩
  · unfold Valid
    decide +kernel
  · decide +kernel

theorem start9 : Seed 9 19 := by
  exact grow (n := 1) (m := 3) (by
    refine ⟨[], [[1], [2]], ?_, rfl⟩
    unfold Valid
    decide +kernel)

theorem start10 : Seed 10 19 := by
  exact grow (n := 2) (m := 3) (by
    refine ⟨[0], [[1,0], [2,0]], ?_, rfl⟩
    unfold Valid
    decide +kernel)

end Designs

theorem lower_seed (n : Nat) (hn : 6 ≤ n) : Seed n (bound n) := by
  by_cases h : n < 14
  · have e : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact start6
    · exact start7
    · exact start8
    · exact start9
    · exact start10
    · exact start11
    · exact start12
    · exact start13
  · have hs := grow (lower_seed (n-8) (by omega))
    rw [show n-8+8 = n by omega, show bound (n-8)+16 = bound n by
      unfold bound; split <;> split <;> omega] at hs
    exact hs
termination_by n
decreasing_by omega

theorem lower (n : Nat) (hn : 6 ≤ n) :
    ∃ C : Code, Valid n C ∧ C.length = bound n := by
  obtain ⟨t,C,h,l⟩ := lower_seed n hn
  exact ⟨(0 :: t) :: C,h,l⟩

namespace Form

/-! ## Binary symplectic coordinates for the upper bound
A cell is a plane over F₂. The three letters are precisely its nonzero points.
Lists used together in a vector addition will have equal length.
-/
abbrev Cell := Bool × Bool
abbrev V := List Cell

def zero : Cell := (false,false)
def enc : Letter → Cell := fun a =>
  if a = 0 then (true,false) else if a = 1 then (false,true) else (true,true)
def plus (x y : Cell) : Cell := (x.1 ^^ y.1, x.2 ^^ y.2)
def polar (x y : Cell) : Bool := (x.1 && y.2) ^^ (x.2 && y.1)
def q (x : Cell) : Bool := x.1 || x.2

theorem plus_cancel : ∀ a b : Cell, plus a (plus a b) = b := by simp only [Prod.forall]; decide +kernel
theorem polar_symm : ∀ a b : Cell, polar a b = polar b a := by simp only [Prod.forall]; decide +kernel
theorem polar_self : ∀ a : Cell, polar a a = false := by simp only [Prod.forall]; decide +kernel
theorem polar_add : ∀ a b c : Cell, polar a (plus b c) = (polar a b ^^ polar a c) := by
  simp only [Prod.forall]; decide +kernel
theorem q_add : ∀ a b : Cell, q (plus a b) = (q a ^^ q b ^^ polar a b) := by simp only [Prod.forall]; decide +kernel
theorem q_letter : ∀ a : Letter, q (enc a) = true := by decide +kernel
theorem polar_letter : ∀ a b : Letter, polar (enc a) (enc b) = decide (a ≠ b) := by
  decide +kernel

def add (x y : V) : V := List.zipWith plus x y
def B : V → V → Bool
  | a :: x, b :: y => polar a b ^^ B x y
  | _, _ => false
def Q : V → Bool
  | [] => false
  | a :: x => q a ^^ Q x

def odd (n : Nat) : Bool := decide (n % 2 = 1)
theorem odd_step (n : Nat) : odd (n+1) = !odd n := by
  unfold odd
  by_cases h : n % 2 = 1
  · simp [h, show (n+1)%2 ≠ 1 by omega]
  · simp [h, show (n+1)%2 = 1 by omega]

theorem B_word (x y : Word) : B (x.map enc) (y.map enc) = odd (dist x y) := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      by_cases h : a = b
      · subst b; simp [B, polar_self, ih, dist]
      · simp [B, polar_letter, ih, dist, h, Nat.add_comm 1, odd_step]

theorem Q_word (x : Word) : Q (x.map enc) = odd x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [Q, q_letter, ih, odd_step]

theorem add_len {x y : V} {n : Nat} (hx : x.length = n) (hy : y.length = n) :
    (add x y).length = n := by simp [add,hx,hy]

theorem add_cancel {x y : V} (e : x.length = y.length) : add x (add x y) = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [add]
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      change plus a (plus a b) :: add x (add x y) = b :: y
      rw [plus_cancel, ih e]

theorem B_symm (x y : V) : B x y = B y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => rw [B, B, polar_symm, ih]

@[simp] theorem B_self (x : V) : B x x = false := by
  induction x <;> simp [B, polar_self, *]

theorem B_add (z : V) {x y : V} (e : x.length = y.length) :
    B z (add x y) = (B z x ^^ B z y) := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [add,B]
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      cases z with
      | nil => rfl
      | cons c z =>
        change (polar c (plus a b) ^^ B z (add x y)) = _
        rw [polar_add, ih z e, B, B, Bool.xor_assoc, Bool.xor_assoc,
          Bool.xor_left_comm (polar c b)]

theorem B_add_left (z : V) {x y : V} (e : x.length = y.length) :
    B (add x y) z = (B x z ^^ B y z) := by
  rw [B_symm, B_add z e, B_symm z x, B_symm z y]

theorem Q_add {x y : V} (e : x.length = y.length) :
    Q (add x y) = (Q x ^^ Q y ^^ B x y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [add,Q,B]
  | cons a x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      change (q (plus a b) ^^ Q (add x y)) = _
      rw [q_add, ih e, Q, Q, B]
      simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]

@[simp] theorem B_zero (x : V) (n : Nat) : B x (List.replicate n zero) = false := by
  induction n generalizing x with
  | zero => cases x <;> rfl
  | succ n ih =>
    cases x <;> simp [B, List.replicate_succ, show ∀ a, polar a zero = false by simp only [Prod.forall]; decide, ih]

@[simp] theorem Q_zero (n : Nat) : Q (List.replicate n zero) = false := by
  induction n <;> simp [List.replicate_succ, Q, show q zero = false from rfl, *]
end Form
end OddTernary

namespace OddTernary.Form

/-! ## Counting vectors and signed sums without a dimension axiom -/
def sign (p : Bool) : Int := if p then -1 else 1

def mass : List V → Int
  | [] => 0
  | x :: s => sign (Q x) + mass s

theorem mass_append (s t : List V) : mass (s ++ t) = mass s + mass t := by
  induction s <;> simp [mass, *, Int.add_assoc]

theorem mass_map {s : List V} {f : V → V} (p : Bool)
    (h : ∀ x ∈ s, Q (f x) = (p ^^ Q x)) :
    mass (s.map f) = sign p * mass s := by
  induction s with
  | nil => simp [mass]
  | cons x s ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, mass, mass, ih h.2, h.1, Int.mul_add]
    cases p <;> cases Q x <;> simp [sign]

theorem complete_list {α : Type} {s t : List α} (hd : s.Nodup) (h : ∀ x ∈ s, x ∈ t) :
    ∃ r, (s ++ r).Perm t := by
  induction s generalizing t with
  | nil => exact ⟨t, List.Perm.refl t⟩
  | cons x s ih =>
    rw [List.nodup_cons] at hd
    rw [List.forall_mem_cons] at h
    obtain ⟨u,v,rfl⟩ := List.append_of_mem h.1
    have sub : ∀ a ∈ s, a ∈ u ++ v := by
      intro a ha
      have f := h.2 a ha
      rw [List.mem_append, List.mem_cons] at f
      rw [List.mem_append]
      rcases f with hu | rfl | hv
      · exact .inl hu
      · exact False.elim (hd.1 ha)
      · exact .inr hv
    obtain ⟨r,hr⟩ := ih hd.2 sub
    exact ⟨r, (List.Perm.cons x hr).trans List.perm_middle.symm⟩

theorem mass_perm {s t : List V} (h : s.Perm t) : mass s = mass t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [mass,ih]
  | swap => simp only [mass]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem compare_lists {s t : List V} (hd : s.Nodup) (h : ∀ x ∈ s, x ∈ t) :
    s.length < t.length ∨ (s.length = t.length ∧ mass s = mass t) := by
  obtain ⟨r,hr⟩ := complete_list hd h
  have l := hr.length_eq
  cases r with
  | nil =>
    rw [List.append_nil] at hr
    exact .inr ⟨hr.length_eq, mass_perm hr⟩
  | cons x r =>
    rw [List.length_append, List.length_cons] at l
    exact .inl (by omega)

def ambient : Nat → List V
  | 0 => [[]]
  | n+1 =>
    let s := ambient n
    s.map (List.cons (false,false)) ++ s.map (List.cons (false,true)) ++
    s.map (List.cons (true,false)) ++ s.map (List.cons (true,true))

theorem in_ambient (x : V) {n : Nat} (h : x.length = n) : x ∈ ambient n := by
  subst n
  induction x with
  | nil => simp [ambient]
  | cons a x ih =>
    obtain ⟨a,b⟩ := a
    cases a <;> cases b <;> simp [ambient, ih]

theorem ambient_size (n : Nat) : (ambient n).length = 4^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ambient, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem ambient_mass (n : Nat) : mass (ambient n) = (-2)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step (c : Cell) : mass ((ambient n).map (List.cons c)) =
        sign (q c) * mass (ambient n) := mass_map (q c) (by intros; rfl)
    simp only [ambient, mass_append, step, ih, Int.pow_succ]
    simp [sign, q]
    <;> omega

/-! ## Adjoin one or two independent directions -/
def expandBy (u : V) (s : List V) := s ++ s.map (add u)

def Sized (n : Nat) (s : List V) := ∀ x ∈ s, x.length = n
def Perp (z : V) (s : List V) := ∀ x ∈ s, B z x = false

theorem expand_size {n : Nat} {s : List V} {u : V} (hs : Sized n s) (hu : u.length = n) :
    Sized n (expandBy u s) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hs _ h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact add_len hu (hs _ hy)

theorem expand_perp {n : Nat} {s : List V} {u z : V} (hs : Sized n s) (hu : u.length = n)
    (hz : Perp z s) (hzu : B z u = false) : Perp z (expandBy u s) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hz _ h
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [B_add _ (hu.trans (hs _ hy).symm), hzu, hz _ hy]
    rfl

theorem expand_nodup {n : Nat} {s : List V} {u v : V} (hs : Sized n s) (hu : u.length = n)
    (hd : s.Nodup) (hv : Perp v s) (hvu : B v u = true) : (expandBy u s).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hd, ?_, ?_⟩
  · unfold List.Nodup at *
    rw [List.pairwise_map]
    apply hd.imp_of_mem
    intro a b ha hb ne h
    have e := congrArg (add u) h
    rw [add_cancel (hu.trans (hs _ ha).symm), add_cancel (hu.trans (hs _ hb).symm)] at e
    exact ne e
  · intro a ha b hb he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have h := hv _ ha
    rw [he, B_add _ (hu.trans (hs _ hy).symm), hvu, hv _ hy] at h
    contradiction

theorem double_nodup {n : Nat} {s : List V} {u v : V}
    (hs : Sized n s) (hu : u.length = n) (hv : v.length = n)
    (hd : s.Nodup) (h1 : Perp u s) (h2 : Perp v s) (h : B u v = true) :
    (expandBy v (expandBy u s)).Nodup :=
  expand_nodup (expand_size hs hu) hv (expand_nodup hs hu hd h2 (by rwa [B_symm]))
    (expand_perp hs hu h1 (B_self u)) h

theorem double_mass {n : Nat} {s : List V} {u v : V} {p : Bool}
    (hs : Sized n s) (hu : u.length = n) (hv : v.length = n)
    (h1 : Perp u s) (h2 : Perp v s) (h : B u v = true)
    (qu : Q u = p) (qv : Q v = p) :
    mass (expandBy v (expandBy u s)) = if p then -(2 * mass s) else 2 * mass s := by
  have a : mass (s.map (add u)) = sign p * mass s := by
    apply mass_map
    intro x hx
    rw [Q_add (hu.trans (hs _ hx).symm), h1 _ hx, qu, Bool.xor_false]
  have b : mass (s.map (add v)) = sign p * mass s := by
    apply mass_map
    intro x hx
    rw [Q_add (hv.trans (hs _ hx).symm), h2 _ hx, qv, Bool.xor_false]
  have c : mass (s.map (add v ∘ add u)) = sign true * mass s := by
    apply mass_map
    intro x hx
    have e := hu.trans (hs _ hx).symm
    rw [Function.comp_apply, Q_add (hv.trans (add_len hu (hs _ hx)).symm), Q_add e,
      B_add v e, B_symm v u, h, h1 _ hx, h2 _ hx, qu, qv]
    cases p <;> cases Q x <;> rfl
  unfold expandBy
  rw [List.map_append, List.map_map, mass_append, mass_append, mass_append, a, b, c]
  cases p <;> simp [sign] <;> omega

/-! ## Pair elimination
For two chosen rows u,v, translate every remaining row x by u+v. All new rows
are perpendicular to both u and v. Mutual pairings are unchanged and Q flips.
-/
structure Rows (n : Nat) (p : Bool) (s : List V) : Prop where
  len : Sized n s
  valQ : ∀ x ∈ s, Q x = p
  pairs : s.Pairwise (fun x y => B x y = true)

theorem of_valid {n : Nat} {C : Code} (h : Valid n C) :
    Rows n (odd n) (C.map (List.map enc)) := by
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rw [List.length_map, h.1 _ hw]
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rw [Q_word, h.1 _ hw]
  · rw [List.pairwise_map]
    apply h.2.imp
    intro x y he
    simp [B_word,odd,he]

theorem remove_pair {n : Nat} {p : Bool} {u v : V} {s : List V}
    (h : Rows n p (u :: v :: s)) :
    Rows n (!p) (s.map (add (add u v))) ∧
    Perp u (s.map (add (add u v))) ∧ Perp v (s.map (add (add u v))) := by
  obtain ⟨hl,hq,hb⟩ := h
  simp only [Sized, List.forall_mem_cons, List.pairwise_cons] at hl hq hb
  obtain ⟨hu,hv,hs⟩ := hl
  obtain ⟨qu,qv,qs⟩ := hq
  obtain ⟨⟨uv,us⟩,vs,bs⟩ := hb
  have e := hu.trans hv.symm
  have d := add_len hu hv
  have perp (x : V) (hx : x ∈ s) : B (add u v) x = false := by
    rw [B_add_left _ e, us _ hx, vs _ hx]
    rfl
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact add_len d (hs _ hy)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [Q_add (d.trans (hs _ hy).symm), Q_add e, perp _ hy, uv, qu, qv, qs _ hy]
    cases p <;> rfl
  · rw [List.pairwise_map]
    apply bs.imp_of_mem
    intro x y hx hy xy
    rw [B_add_left _ (d.trans (hs _ hx).symm), B_add _ (d.trans (hs _ hy).symm),
      B_add _ (d.trans (hs _ hy).symm), B_self, perp _ hy, B_symm x (add u v),
      perp _ hx, xy]
    rfl
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [B_add _ (d.trans (hs _ hy).symm), B_add _ e, B_self, uv, us _ hy]
    rfl
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [B_add _ (d.trans (hs _ hy).symm), B_add _ e, B_self, B_symm v u, uv, vs _ hy]
    rfl

/-- Signed weight of the 4^k sums of 2k rows with common value p of Q. -/
def weight : Nat → Bool → Int
  | 0, _ => 1
  | k+1, p => if p then -(2 * weight k (!p)) else 2 * weight k (!p)

theorem span_exists {n : Nat} (k : Nat) {p : Bool} {L : List V}
    (h : Rows n p L) (len : L.length = 2*k) :
    ∃ s : List V, Sized n s ∧ s.Nodup ∧ s.length = 4^k ∧ mass s = weight k p ∧
      ∀ z, Perp z L → Perp z s := by
  induction k generalizing p L with
  | zero =>
    refine ⟨[List.replicate n zero], ?_, by simp, rfl, ?_, ?_⟩
    · simp [Sized]
    · simp [mass, sign, weight]
    · simp [Perp]
  | succ k ih =>
    match L with
    | [] => simp at len; omega
    | [_] => simp at len; omega
    | u :: v :: xs =>
      obtain ⟨g,gu,gv⟩ := remove_pair h
      have ll : (xs.map (add (add u v))).length = 2*k := by
        simp only [List.length_cons] at len
        rw [List.length_map]; omega
      obtain ⟨s,hs,hd,hn,hm,ho⟩ := ih g ll
      have us := ho u gu
      have vs := ho v gv
      have hu := h.len u (by simp)
      have hv := h.len v (by simp)
      have uv := (List.pairwise_cons.mp h.pairs).1 v (by simp)
      refine ⟨expandBy v (expandBy u s), expand_size (expand_size hs hu) hv,
        double_nodup hs hu hv hd us vs uv, ?_, ?_, ?_⟩
      · simp only [expandBy, List.length_append, List.length_map, hn, Nat.pow_succ]
        omega
      · rw [double_mass hs hu hv us vs uv (h.valQ u (by simp)) (h.valQ v (by simp)), hm, weight]
      · intro z hz
        simp only [Perp, List.forall_mem_cons] at hz
        refine expand_perp (expand_size hs hu) hv (expand_perp hs hu (ho z ?_) hz.1) hz.2.1
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        have hy' := h.len y (by simp [hy])
        rw [B_add _ ((add_len hu hv).trans hy'.symm), B_add _ (hu.trans hv.symm),
          hz.1,hz.2.1,hz.2.2 _ hy]
        rfl

/-! ## The two possible signs and the sharp obstruction -/
theorem weight_step (k : Nat) (p : Bool) : weight (k+2) p = -(4 * weight k p) := by
  cases p <;> simp [weight] <;> omega

theorem weight_eval (n : Nat) :
    weight n (odd n) = if n % 4 < 2 then (-2 : Int)^n else -((-2 : Int)^n) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k+2 =>
    rw [weight_step, odd_step, odd_step, Bool.not_not, weight_eval k,
      Int.pow_succ, Int.pow_succ]
    split <;> split <;> omega

theorem nonzero (n : Nat) : (-2 : Int)^n ≠ 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_ne_zero ih (by decide)

theorem restriction {n k : Nat} {C : Code} (h : Valid n C) (hsize : 2*k ≤ C.length) :
    k < n ∨ (k = n ∧ n % 4 < 2) := by
  have h' : Valid n (C.take (2*k)) :=
    ⟨fun x hx => h.1 x (List.mem_of_mem_take hx), h.2.take⟩
  obtain ⟨s,hs,hd,hl,hm,_⟩ := span_exists k (of_valid h') (by
    rw [List.length_map,List.length_take,Nat.min_eq_left hsize])
  have ht := compare_lists (t := ambient n) hd (fun x hx => in_ambient x (hs _ hx))
  rw [hl,ambient_size,hm,ambient_mass] at ht
  by_cases hn : k < n
  · exact Or.inl hn
  have e : k = n := by
    apply Classical.byContradiction; intro ne
    have := Nat.pow_lt_pow_right (a := 4) (by decide) (show n < k by omega)
    omega
  subst k
  refine Or.inr ⟨rfl,?_⟩
  have w := (ht.resolve_left (Nat.lt_irrefl _)).2
  rw [weight_eval] at w
  split at w
  · assumption
  · have := nonzero n
    omega

end OddTernary.Form
namespace OddTernary

theorem upper {n : Nat} {C : Code} (h : Valid n C) : C.length ≤ bound n := by
  unfold bound
  split
  · apply Classical.byContradiction; intro e
    have := Form.restriction (k := n+1) h (by omega)
    omega
  · apply Classical.byContradiction; intro e
    have := Form.restriction (k := n) h (by omega)
    omega

/-! ## External statement in the ternary cube
The following distance counts coordinates using a filter over all Fin n.
The upper bound quantifies over arbitrary indexed families.
-/
def hamming {n : Nat} (u v : Fin n → Fin 3) : Nat :=
  ((List.finRange n).filter fun j => u j != v j).length

def Possible (n m : Nat) : Prop :=
  ∃ f : Fin m → Fin n → Fin 3, ∀ i j, i ≠ j → hamming (f i) (f j) % 2 = 1

theorem dist_ofFn {n : Nat} (u v : Fin n → Fin 3) :
    dist (List.ofFn u) (List.ofFn v) = hamming u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dist, ih]
    unfold hamming
    rw [List.finRange_succ, List.filter_cons, List.filter_map]
    by_cases h : u 0 = v 0
    · simp [h, Function.comp_def]
    · simp [h, Function.comp_def, Nat.add_comm]

theorem indexed_to_list {n m : Nat} (h : Possible n m) :
    ∃ C, Valid n C ∧ C.length = m := by
  obtain ⟨f,hf⟩ := h
  let C := List.ofFn fun i => List.ofFn (f i)
  refine ⟨C, ⟨?_,?_⟩, List.length_ofFn⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact List.length_ofFn
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    unfold C
    rw [List.getElem_ofFn, List.getElem_ofFn, dist_ofFn]
    exact hf _ _ (Fin.ne_of_lt lt)

theorem list_to_indexed {n m : Nat} {C : Code} (h : Valid n C) (hl : C.length = m) :
    Possible n m := by
  subst m
  let f : Fin C.length → Fin n → Fin 3 := fun i j =>
    (C.get i).get (Fin.cast (h.1 _ (List.get_mem C i)).symm j)
  have restore (i : Fin C.length) : List.ofFn (f i) = C.get i := by
    apply List.ext_getElem
    · rw [List.length_ofFn, h.1 _ (List.get_mem C i)]
    · intro k hk hk'
      rw [List.getElem_ofFn]
      rfl
  refine ⟨f, ?_⟩
  intro i j ne
  rw [← dist_ofFn, restore, restore]
  have hp := List.pairwise_iff_getElem.mp h.2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | gt
  · exact hp _ _ i.isLt j.isLt lt
  · rw [dist_symm]
    exact hp _ _ j.isLt i.isLt gt

theorem family_injective {n m : Nat} (f : Fin m → Fin n → Fin 3)
    (h : ∀ i j, i ≠ j → hamming (f i) (f j) % 2 = 1) :
    ∀ i j, f i = f j → i = j := by
  intro i j e
  apply Classical.byContradiction
  intro ne
  have d := h i j ne
  rw [e, ← dist_ofFn, dist_self] at d
  contradiction

theorem maximal {n m : Nat} (h : Possible n m) : m ≤ bound n := by
  obtain ⟨C,hv,hl⟩ := indexed_to_list h
  exact hl ▸ upper hv

/-- Muñoz's attainment conjecture and the matching upper bound. -/
theorem exact_maximum (n : Nat) (hn : 6 ≤ n) :
    Possible n (bound n) ∧ ∀ m, Possible n m → m ≤ bound n := by
  obtain ⟨C,hv,hl⟩ := lower n hn
  exact ⟨list_to_indexed hv hl, fun _ => maximal⟩

end OddTernary

namespace OddTernary.Small

/-! ## A certified clique bound for the two exceptional dimensions
fuel exhaustion is always inconclusive (false) on a nonempty candidate list.
The checker succeeds only by size or by proving both branches.
-/
abbrev R (a b : Word) := dist a b % 2 = 1

def compatible (x : Word) (s : Code) : Code :=
  s.filter fun y => dist x y % 2 == 1

@[simp] theorem compat_mem {x y : Word} {s : Code} :
    y ∈ compatible x s ↔ y ∈ s ∧ R x y := by simp [compatible,R]

def cap : Nat → Nat → Code → Bool
  | _, _, [] => true
  | 0, _, _::_ => false
  | _+1, 0, _::_ => false
  | f+1, k+1, x :: xs =>
    if xs.length ≤ k then true
    else cap f k (compatible x xs) && cap f (k+1) xs

theorem shorter {x : Word} {L : Code} (mem : x ∈ L) (hp : L.Pairwise R) :
    ∃ t : Code, t.Pairwise R ∧ t.length+1 = L.length ∧
      ∀ y ∈ t, y ∈ L ∧ R x y := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  rw [List.pairwise_append, List.pairwise_cons] at hp
  refine ⟨u ++ v, List.pairwise_append.mpr ⟨hp.1,hp.2.1.2,?_⟩, ?_, ?_⟩
  · intro a ha b hb
    exact hp.2.2 a ha b (by simp [hb])
  · simp [Nat.add_assoc]
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · refine ⟨by simp [h], ?_⟩
      unfold R
      rw [dist_symm]
      exact hp.2.2 y h x (by simp)
    · exact ⟨by simp [h], hp.2.1.1 _ h⟩

theorem cap_sound {f k : Nat} {s L : Code} (cert : cap f k s = true)
    (hp : L.Pairwise R) (sub : ∀ y ∈ L, y ∈ s) : L.length ≤ k := by
  induction f generalizing k s L with
  | zero =>
    cases s with
    | nil =>
      cases L with
      | nil => simp
      | cons x xs => have := sub x (by simp); simp at this
    | cons => simp [cap] at cert
  | succ f ih =>
    cases s with
    | nil =>
      cases L with
      | nil => simp
      | cons x xs => have := sub x (by simp); simp at this
    | cons x xs =>
      cases k with
      | zero => simp [cap] at cert
      | succ k =>
        rw [cap] at cert
        split at cert
        · rename_i small
          have hd : L.Nodup := by
            apply hp.imp
            intro a b h e
            subst b; simp [R,dist_self] at h
          obtain ⟨r,hr⟩ := Form.complete_list hd sub
          have len := hr.length_eq
          rw [List.length_append, List.length_cons] at len
          omega
        · rw [Bool.and_eq_true] at cert
          by_cases hx : x ∈ L
          · obtain ⟨t,ht,hl,hc⟩ := shorter hx hp
            have b : t.length ≤ k := by
              apply ih cert.1 ht
              intro a ha
              obtain ⟨hm,hr⟩ := hc a ha
              apply compat_mem.mpr
              refine ⟨?_,hr⟩
              rcases List.mem_cons.mp (sub a hm) with rfl | hh
              · simp [R,dist_self] at hr
              · exact hh
            omega
          · apply ih cert.2 hp
            intro a ha
            rcases List.mem_cons.mp (sub a ha) with rfl | h
            · exact False.elim (hx ha)
            · exact h

def cube : Nat → Code
  | 0 => [[]]
  | n+1 =>
    let s := cube n
    s.map (List.cons 0) ++ s.map (List.cons 1) ++ s.map (List.cons 2)

def target (n t : Nat) : Word := List.replicate t 1 ++ List.replicate (n-t) 0

def candidates (n t : Nat) : Code :=
  compatible (target n t) (compatible (List.replicate n 0) (cube n))

section Checks
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem check31 : cap 8 2 (candidates 3 1) = true := by decide +kernel
theorem check33 : cap 8 2 (candidates 3 3) = true := by decide +kernel
theorem check51 : cap 62 7 (candidates 5 1) = true := by decide +kernel
theorem check53 : cap 62 7 (candidates 5 3) = true := by decide +kernel
theorem check55 : cap 62 7 (candidates 5 5) = true := by decide +kernel

end Checks

/-! ## Normalize an arbitrary pair
A permutation in each column sends the first row to zero. Columns of agreement
are moved to the end, so the second row starts with exactly d ones.
-/
def renameAt (a b x : Letter) : Letter :=
  if a = b then x - a else if x = a then 0 else if x = b then 1 else 2

theorem rename_eq : ∀ a b x y : Letter, renameAt a b x = renameAt a b y ↔ x = y := by
  decide +kernel
theorem rename_a : ∀ a b : Letter, renameAt a b a = 0 := by decide +kernel
theorem rename_b : ∀ a b : Letter, renameAt a b b = if a = b then 0 else 1 := by
  decide +kernel

def align : Word → Word → Word → Word
  | a :: u, b :: v, c :: w =>
    let t := align u v w
    if a = b then t ++ [renameAt a b c] else renameAt a b c :: t
  | _, _, _ => []

theorem align_len {u v w : Word} (hv : u.length = v.length) (hw : u.length = w.length) :
    (align u v w).length = u.length := by
  induction u generalizing v w with
  | nil => rfl
  | cons a u ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      cases w with
      | nil => simp at hw
      | cons c w =>
        simp only [List.length_cons,Nat.succ.injEq] at hv hw
        rw [align]; split <;> simp [ih hv hw]

theorem align_dist {u v x y : Word} (hv : u.length = v.length)
    (hx : u.length = x.length) (hy : u.length = y.length) :
    dist (align u v x) (align u v y) = dist x y := by
  induction u generalizing v x y with
  | nil =>
    cases x <;> cases y <;> simp [align,dist] <;> simp at hx hy
  | cons a u ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      cases x with
      | nil => simp at hx
      | cons c x =>
        cases y with
        | nil => simp at hy
        | cons d y =>
          simp only [List.length_cons,Nat.succ.injEq] at hv hx hy
          rw [align,align]; split
          · rw [dist_append ((align_len hv hx).trans (align_len hv hy).symm), ih hv hx hy]
            simp [dist,rename_eq,Nat.add_comm]
          · simp [dist,rename_eq,ih hv hx hy]

theorem dist_le (u v : Word) : dist u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [dist]
  | cons a u ih =>
    cases v with
    | nil => simp [dist]
    | cons b v =>
      rw [dist, List.length_cons]; have := ih v; split <;> omega

theorem snoc (n : Nat) (a : Letter) :
    List.replicate n a ++ [a] = List.replicate (n+1) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ (n:=n+1), List.replicate_succ (n:=n), List.cons_append, ih, List.replicate_succ]

theorem align_pair {u v : Word} (h : u.length = v.length) :
    align u v u = List.replicate u.length 0 ∧ align u v v = target u.length (dist u v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [align,target,dist]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      obtain ⟨l,r⟩ := ih h
      have hd := dist_le u v
      rw [align,align,List.length_cons,dist]
      rw [l,r,rename_a,rename_b]
      split
      · simp only [target, Nat.zero_add, List.append_assoc, snoc,
          show u.length + 1 - dist u v = u.length - dist u v + 1 by omega, and_self]
      · simp only [target,Nat.add_comm 1, Nat.add_sub_add_right,List.replicate_succ,
          List.cons_append, and_self]

theorem cube_mem (x : Word) : x ∈ cube x.length := by
  induction x with
  | nil => simp [cube]
  | cons a x ih =>
    have cases3 : ∀ a : Letter, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases cases3 a with rfl|rfl|rfl <;> simp [cube, ih]

end OddTernary.Small

namespace OddTernary
namespace Small

theorem normalized_bound {n f k : Nat}
    (cert : ∀ t, t ≤ n → t % 2 = 1 → cap f k (candidates n t) = true)
    {C : Code} (hc : Valid n C) : C.length ≤ k + 2 := by
  match C with
  | [] => simp
  | [_] => simp
  | u :: v :: L =>
    obtain ⟨hl,hp⟩ := hc
    simp only [List.forall_mem_cons,List.pairwise_cons] at hl hp
    obtain ⟨hu,hv,hs⟩ := hl
    obtain ⟨⟨uv,us⟩,vs,ps⟩ := hp
    have e := hu.trans hv.symm
    have len (x : Word) (hx : x ∈ L) := hu.trans (hs _ hx).symm
    have pp : (L.map (align u v)).Pairwise R := by
      rw [List.pairwise_map]
      apply ps.imp_of_mem
      intro x y hx hy he
      unfold R
      rwa [align_dist e (len _ hx) (len _ hy)]
    have ss : ∀ x ∈ L.map (align u v), x ∈ candidates n (dist u v) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have mem := cube_mem (align u v y)
      rw [align_len e (len y hy),hu] at mem
      have ax := align_pair e
      rw [hu] at ax
      unfold candidates
      rw [compat_mem, compat_mem, ← ax.1, ← ax.2]
      unfold R
      rw [align_dist e rfl (len y hy),align_dist e e (len y hy)]
      exact ⟨⟨mem,us _ hy⟩,vs _ hy⟩
    have sol := cap_sound (cert (dist u v) (by rw [←hu]; exact dist_le u v) uv) pp ss
    rw [List.length_map] at sol
    simp [sol]

theorem three {C : Code} (h : Valid 3 C) : C.length ≤ 4 := by
  apply normalized_bound (k:=2) (f:=8) _ h
  intro t ht ho
  have : t = 1 ∨ t = 3 := by omega
  rcases this with rfl|rfl
  · exact check31
  · exact check33

theorem five {C : Code} (h : Valid 5 C) : C.length ≤ 9 := by
  apply normalized_bound (k:=7) (f:=62) _ h
  intro t ht ho
  have : t = 1 ∨ t = 3 ∨ t = 5 := by omega
  rcases this with rfl|rfl|rfl
  · exact check51
  · exact check53
  · exact check55

/-- The classical ternary tetracode. -/
def tetra : Code :=
  [[0,0,0,0],[0,1,1,1],[0,2,2,2],[1,0,1,2],[1,1,2,0],
   [1,2,0,1],[2,0,2,1],[2,1,0,2],[2,2,1,0]]

end Small

/-- Complete sequence, extended to length 0. -/
def exactSize (n : Nat) : Nat := if n = 3 then 4 else if n = 5 then 9 else bound n

theorem attained (n : Nat) : Possible n (exactSize n) := by
  by_cases big : 6 ≤ n
  · rw [exactSize,if_neg (by omega),if_neg (by omega)]
    exact (exact_maximum n big).1
  have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact list_to_indexed (C := [[]]) (by unfold Valid; decide +kernel) rfl
  · exact list_to_indexed (C := [[0],[1],[2]]) (by unfold Valid; decide +kernel) rfl
  · exact list_to_indexed (C := [[0,0],[0,1],[0,2]]) (by unfold Valid; decide +kernel) rfl
  · exact list_to_indexed (C := [[0,0,0],[0,0,1],[1,1,2],[1,2,2]])
      (by unfold Valid; decide +kernel) rfl
  · exact list_to_indexed (C := Small.tetra) (by unfold Valid; decide +kernel) rfl
  · exact list_to_indexed (C := Small.tetra.map (List.cons 0))
      (by unfold Valid; decide +kernel) rfl

/-- Complete classification of sizes, including both low-dimensional exceptions. -/
theorem classification (n m : Nat) : Possible n m ↔ m ≤ exactSize n := by
  constructor
  · intro h
    obtain ⟨C,hv,hl⟩ := indexed_to_list h
    rw [← hl, exactSize]
    split
    · subst n; exact Small.three hv
    · split
      · subst n; exact Small.five hv
      · exact upper hv
  · intro le
    obtain ⟨C,hv,hl⟩ := indexed_to_list (attained n)
    apply list_to_indexed (C := C.take m)
    · exact ⟨fun _ hx => hv.1 _ (List.mem_of_mem_take hx), hv.2.take⟩
    · rw [List.length_take,hl,Nat.min_eq_left le]

/-! ## The original binomial-exponent notation -/
theorem triangular_parity (n : Nat) :
    (n * (n-1) / 2) % 2 = 0 ↔ n % 4 < 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : (n+1)*((n+1)-1) = n*(n-1)+2*n := by
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_sub, Nat.one_mul, Nat.mul_one]
      have : n ≤ n*n := by
        cases n with
        | zero => decide
        | succ k => rw [Nat.mul_succ]; omega
      omega
    rw [e]
    omega

theorem minus_one_pow (k : Nat) : (-1 : Int)^k = if k%2 = 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ,ih]
    split <;> split <;> first | rfl | omega

theorem formula (n : Nat) (h : 6 ≤ n) :
    (exactSize n : Int) = 2*(n : Int) + (-1 : Int)^(n*(n-1)/2) := by
  rw [minus_one_pow, exactSize, if_neg (by omega), if_neg (by omega), bound]
  simp only [triangular_parity]
  split <;> omega

/-- A direct version using only indexed ternary words, a coordinate count,
and the integer 2n + (-1)^(n choose 2). -/
theorem munoz (n : Nat) (h : 6 ≤ n) (m : Nat) :
    (∃ f : Fin m → Fin n → Fin 3, ∀ i j, i ≠ j →
      ((List.finRange n).filter fun k => f i k != f j k).length % 2 = 1) ↔
    (m : Int) ≤ 2*(n : Int) + (-1 : Int)^(n*(n-1)/2) := by
  change Possible n m ↔ _
  rw [classification, ← formula n h]
  omega
end OddTernary

namespace OddTernary.Pauli

/-! ## Full-support Pauli strings
Each phase r : Fin 4 represents i^r. A state here is a computational basis
vector with phase. Equality of these actions on a basis determines the linear
operators. The letters 0,1,2 label X,Y,Z, respectively. No identity is allowed.
-/
abbrev Phase := Fin 4
abbrev Bits (n : Nat) := Fin n → Bool
abbrev StringOp (n : Nat) := Fin n → Fin 3

def change (a : Fin 3) (x : Bool) : Bool := if a = 2 then x else !x
def localPhase (a : Fin 3) (x : Bool) : Phase :=
  if a = 0 then 0 else if a = 1 then (if x then 3 else 1) else (if x then 2 else 0)

def flipBits {n : Nat} (a : StringOp n) (x : Bits n) : Bits n := fun j => change (a j) (x j)

def total {n : Nat} (a : StringOp n) (x : Bits n) : List (Fin n) → Phase
  | [] => 0
  | j :: js => localPhase (a j) (x j) + total a x js

def act {n : Nat} (a : StringOp n) (s : Bits n × Phase) : Bits n × Phase :=
  (flipBits a s.1, s.2 + total a s.1 (List.finRange n))

def neg {n : Nat} (s : Bits n × Phase) : Bits n × Phase := (s.1, s.2 + 2)

def Anti {n : Nat} (a b : StringOp n) : Prop :=
  ∀ s, act a (act b s) = neg (act b (act a s))

def tag (d : Nat) : Phase := if d % 2 = 1 then 2 else 0

theorem local_change : ∀ a b : Fin 3, ∀ x : Bool,
    change a (change b x) = change b (change a x) := by decide +kernel

theorem local_swap : ∀ a b : Fin 3, ∀ x : Bool,
    localPhase b x + localPhase a (change b x) =
    (localPhase a x + localPhase b (change a x)) + (if a = b then 0 else 2) := by
  decide +kernel

theorem regroup : ∀ p q r s : Phase, (p + q) + (r + s) = (p + r) + (q + s) := by
  decide +kernel
theorem assoc : ∀ p q r : Phase, (p + q) + r = p + (q + r) := by decide +kernel
theorem cancel : ∀ p q r : Phase, p + q = p + r → q = r := by decide +kernel

theorem tag_step (d : Nat) : (2 : Phase) + tag d = tag (d+1) := by
  unfold tag
  split <;> split <;> first | rfl | omega

theorem swap {n : Nat} (a b : StringOp n) (x : Bits n) (js : List (Fin n)) :
    total b x js + total a (flipBits b x) js =
    (total a x js + total b (flipBits a x) js) +
      tag (js.filter fun j => a j != b j).length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [total]
    rw [regroup, ih, regroup (localPhase (a j) (x j)) (total a x js)]
    unfold flipBits
    rw [local_swap, regroup, List.filter_cons]
    by_cases he : a j = b j
    · simp [he]
    · simp [he, tag_step]

theorem act_swap {n : Nat} (a b : StringOp n) (s : Bits n × Phase) :
    act a (act b s) =
    ((act b (act a s)).1, (act b (act a s)).2 + tag (hamming a b)) := by
  apply Prod.ext
  · funext j
    exact local_change _ _ _
  · simp only [act, assoc, hamming]
    rw [swap, assoc (total a s.1 (List.finRange n))]

theorem anti_iff {n : Nat} (a b : StringOp n) : Anti a b ↔ hamming a b % 2 = 1 := by
  constructor
  · intro h
    have e := h (fun _ => false, 0)
    rw [act_swap] at e
    have eq := cancel _ _ _ (congrArg Prod.snd e)
    change tag (hamming a b) = 2 at eq
    unfold tag at eq
    split at eq
    · assumption
    · contradiction
  · intro h s
    rw [act_swap]
    simp [neg,tag,h]

def Realizable (n m : Nat) : Prop :=
  ∃ f : Fin m → StringOp n, ∀ i j, i ≠ j → Anti (f i) (f j)

theorem pauli_sizes (n m : Nat) : Realizable n m ↔ m ≤ exactSize n := by
  rw [← classification]
  simp only [Realizable, Possible, anti_iff, StringOp]

/-- The attainment question at the end of Sarkar and van den Berg (2019). -/
theorem full_size (n : Nat) (hn : 1 ≤ n) :
    Realizable n (2*n+1) ↔ n = 1 ∨ n = 4 ∨ (8 ≤ n ∧ n % 4 < 2) := by
  rw [pauli_sizes]
  unfold exactSize bound
  split
  · omega
  split
  · omega
  split <;> omega

end OddTernary.Pauli

#print axioms OddTernary.lower
#print axioms OddTernary.upper
#print axioms OddTernary.exact_maximum
#print axioms OddTernary.classification
#print axioms OddTernary.munoz
#print axioms OddTernary.Pauli.full_size
