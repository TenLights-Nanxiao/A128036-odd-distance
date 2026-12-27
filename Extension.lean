import Historical

/-! A one-coordinate substitution for arbitrary odd length.
The auxiliary code has two distinguished words u,v differing everywhere.
The remaining list D replaces a distinguished word of the original code.
The extension itself only needs the list definitions and elementary parity.
We reuse Historical.seed_of_possible to normalize an arbitrary nonempty family.
-/

namespace TernaryExtension
open OddTernary

def color (u v x : Letter) : Letter :=
  if x = u then 1 else if x = v then 2 else 0

def norm : Word → Word → Word → Word
  | a::u,b::v,c::w => color a b c :: norm u v w
  | _,_,_ => []

def rep (r : Nat) (i : Letter) : Word := List.replicate r i

theorem dist_le (s t : Word) : dist s t ≤ s.length := by
  induction s generalizing t with
  | nil => simp [dist]
  | cons a s ih =>
    cases t with
    | nil => simp [dist]
    | cons b t =>
      have := ih t
      simp only [dist,List.length_cons]
      split <;> omega

theorem hit (u v x : Word) (r : Nat)
    (hu : u.length = r) (hv : v.length = r) (hx : x.length = r) (h : dist u v = r) :
    (norm u v x).length = r ∧
    dist (norm u v x) (rep r 1) = dist u x ∧
    dist (norm u v x) (rep r 2) = dist v x ∧
    dist (norm u v x) (rep r 0) + dist u x + dist v x = 2*r := by
  have localStep : ∀ a b c : Letter, a ≠ b →
      (if color a b c = 1 then 0 else 1) = (if a=c then 0 else 1) ∧
      (if color a b c = 2 then 0 else 1) = (if b=c then 0 else 1) ∧
      (if color a b c = 0 then 0 else 1) + (if a=c then 0 else 1) +
        (if b=c then 0 else 1) = 2 := by decide +kernel
  induction r generalizing u v x with
  | zero =>
    simp only [List.length_eq_zero_iff] at hu hv hx
    subst u v x
    decide
  | succ r ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        cases x with
        | nil => simp at hx
        | cons c x =>
          simp only [List.length_cons,Nat.succ.injEq] at hu hv hx
          rw [dist] at h
          have hi := dist_le u v
          have ne : a ≠ b := by intro e; rw [if_pos e] at h; omega
          rw [if_neg ne] at h
          obtain ⟨hl,h1,h2,h0⟩ := ih u v x hu hv hx (by omega)
          obtain ⟨s1,s2,s0⟩ := localStep a b c ne
          have step (j : Letter) : rep (r+1) j = j :: rep r j := List.replicate_succ
          simp only [norm,List.length_cons,step,dist]
          omega

theorem iso (u v x y : Word) (r : Nat)
    (hu : u.length = r) (hv : v.length = r) (hx : x.length = r) (hy : y.length = r)
    (h : dist u v = r) :
    dist (norm u v x) (norm u v y) = dist x y := by
  have e : ∀ a b : Letter, a ≠ b → ∀ c d : Letter, (color a b c = color a b d) ↔ c = d := by decide +kernel
  induction r generalizing u v x y with
  | zero =>
    simp only [List.length_eq_zero_iff] at hu hv hx hy
    subst u v x y
    rfl
  | succ r ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        cases x with
        | nil => simp at hx
        | cons c x =>
          cases y with
          | nil => simp at hy
          | cons d y =>
            simp only [List.length_cons,Nat.succ.injEq] at hu hv hx hy
            rw [dist] at h
            have := dist_le u v
            have ne : a ≠ b := by intro z; rw [if_pos z] at h; omega
            rw [if_neg ne] at h
            simp only [norm,dist,e a b ne,ih u v x y hu hv hx hy (by omega)]

def Good (r : Nat) (B : Code) : Prop :=
  (∀ w ∈ B, w.length = r ∧ ∀ c : Letter,
    dist w (rep r c) % 2 = if c = 0 then 0 else 1) ∧
  B.Pairwise (fun x y => dist x y % 2 = 1)

theorem make_block {r : Nat} {u v : Word} {D : Code}
    (hd : Valid r (u::v::D)) (full : dist u v = r) :
    Good r (D.map (norm u v)) := by
  obtain ⟨hl,hp⟩ := hd
  simp only [List.forall_mem_cons] at hl
  simp only [List.pairwise_cons,List.forall_mem_cons] at hp
  obtain ⟨hu,hv,hs⟩ := hl
  obtain ⟨⟨_,pa⟩,pb,ps⟩ := hp
  constructor
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨len,h1,h2,h0⟩ := hit u v x r hu hv (hs x hx) full
    refine ⟨len, ?_⟩
    intro c
    have hxa := pa x hx
    have hxb := pb x hx
    have cases3 : c = 0 ∨ c = 1 ∨ c = 2 := (by
      have e : ∀ i : Letter, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
      exact e c)
    rcases cases3 with rfl|rfl|rfl
    · rw [if_pos rfl]
      omega
    · rw [h1,if_neg (by decide)]
      exact hxa
    · rw [h2,if_neg (by decide)]
      exact hxb
  · rw [List.pairwise_map]
    apply ps.imp_of_mem
    intro x y hx hy hxy
    rwa [iso u v x y r hu hv (hs x hx) (hs y hy) full]

def stretchBy (r : Nat) : Word → Word
  | [] => []
  | a::t => rep r a ++ t

theorem rep_len (r : Nat) (a : Letter) : (rep r a).length = r := by simp [rep]

theorem rep_dist (r : Nat) (a b : Letter) :
    dist (rep r a) (rep r b) = if a=b then 0 else r := by
  induction r with
  | zero => simp [rep, dist]
  | succ r ih =>
    have step (i : Letter) : rep (r+1) i = i :: rep r i := List.replicate_succ
    rw [step,step,dist,ih]
    split <;> omega

theorem repeat_parity {r : Nat} (hr : r%2=1) (x y : Word) :
    dist (stretchBy r x) (stretchBy r y) % 2 = dist x y % 2 := by
  cases x with
  | nil => simp [stretchBy,dist]
  | cons a x =>
    cases y with
    | nil => simp [stretchBy,dist]
    | cons b y =>
      rw [stretchBy,stretchBy,dist_append ((rep_len r a).trans (rep_len r b).symm),
        rep_dist,dist]
      split <;> omega

theorem between {r : Nat} {B : Code} (hb : Good r B) {w : Word} (hw : w ∈ B)
    (t y : Word) : dist (w ++ t) (stretchBy r y) % 2 = dist (0 :: t) y % 2 := by
  cases y with
  | nil => simp [stretchBy,dist]
  | cons a y =>
    rw [stretchBy,dist_append ((hb.1 w hw).1.trans (rep_len r a).symm),
      Nat.add_mod,(hb.1 w hw).2 a,dist]
    simp only [show (0 : Letter) = a ↔ a = 0 from eq_comm]
    split <;> omega

theorem splice_general {n r : Nat} {B C : Code} {t : Word}
    (hr : r%2=1) (hb : Good r B) (hc : Valid n ((0 :: t) :: C)) :
    Valid (n+r-1) (B.map (fun w => w ++ t) ++ C.map (stretchBy r)) := by
  obtain ⟨hl,hp⟩ := hc
  rw [List.forall_mem_cons, List.length_cons] at hl
  rw [List.pairwise_cons] at hp
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hw | hy
    · obtain ⟨w,hw1,rfl⟩ := List.mem_map.mp hw
      rw [List.length_append, (hb.1 w hw1).1]
      omega
    · obtain ⟨y,hy1,rfl⟩ := List.mem_map.mp hy
      have hs := hl.2 y hy1
      cases y with
      | nil => simp at hs; omega
      | cons d y =>
        rw [stretchBy,List.length_append,rep_len]
        rw [List.length_cons] at hs
        omega
  · rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨hb.2.imp_of_mem ?_,hp.2.imp ?_,?_⟩
    · intro a b ha hbr hab
      rw [dist_append ((hb.1 _ ha).1.trans (hb.1 _ hbr).1.symm), dist_self, Nat.add_zero]
      exact hab
    · intro a b hab
      rwa [repeat_parity hr]
    · intro a ha b hbr
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hbr
      rw [between hb hw]
      exact hp.1 y hy

/-- Two distinguished words plus D form the auxiliary code.
    Its odd length is forced by the distinguished pair. -/
theorem extension {r n m : Nat} {u v : Word} {D : Code}
    (hd : Valid r (u::v::D)) (full : dist u v = r)
    (hn : 0 < n) (hm : 0 < m) (h : Possible n m) :
    Possible (n+r-1) (m+D.length-1) := by
  have hr : r%2=1 := by
    rw [← full]
    exact (List.pairwise_cons.mp hd.2).1 v (by simp)
  obtain ⟨t,C,hv,hl⟩ := Historical.seed_of_possible hn hm h
  apply list_to_indexed (splice_general hr (make_block hd full) hv)
  simp only [List.length_append,List.length_map]
  omega

theorem eight {n m : Nat} (hn : 0 < n) (hm : 0 < m) (h : Possible n m) :
    Possible (n+8) (m+16) := by
  have e := extension (D:=Historical.c::Historical.other) Historical.val9
    Historical.witnesses.1 hn hm h
  exact e

#print axioms extension
#print axioms eight
end TernaryExtension

