import Lax641446.TowerExpressionSize
import Mathlib.Tactic

namespace Lax641446Proofs.TowerExpressionSize
open Lax641446.TowerExpressionSize Lax641446.TowerCompanion Lax641446.TowerCompanionPowers
open Lax641446.TowerGroundMatrix Lax641446.TowerMonomialBounds Lax641446.TowerPowerTest
variable {G r n h : ℕ}

def Cap (G : ℕ) (A : Entries r n) (h : ℕ) : Prop :=
  ∀ i j, (A i j).size ≤ G^h

theorem Cap.mono {A : Entries r n} (a : Cap G A h) (g : 0<G) {k : ℕ} (hk : h≤k) :
    Cap G A k := fun i j => (a i j).trans (Nat.pow_le_pow_right g hk)

theorem small (c : Term) (sc : c.size=1) (g : 0<G) : Cap G (scalar (r:=r) (n:=n) c) h := by
  intro i j
  have : 1≤G^h := Nat.one_le_pow _ _ g
  unfold scalar
  split <;> simp only [sc,Term.size] <;> exact this

theorem foldSize (B : List Term) (t : ℕ) (b : ∀ a ∈ B, a.size ≤ t) :
    (B.foldr Term.add Term.zero).size ≤ 1 + B.length * (t+1) := by
  induction B with
  | nil => simp [Term.size]
  | cons x xs ih =>
    have := ih (fun a ha => b a (List.mem_cons_of_mem x ha))
    have := b x List.mem_cons_self
    simp only [List.foldr_cons,Term.size,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem mult {A B : Entries r n} (g : 8≤G) (room : 8*r^n≤G)
    (a : Cap G A h) (b : Cap G B h) : Cap G (product A B) (h+1) := by
  intro i j
  unfold product
  apply (foldSize _ (G^h+G^h+1) ?_).trans
  · rw [List.length_ofFn,pow_succ]
    have pos : 1≤G^h := Nat.one_le_pow _ _ (by omega)
    have h₁ := Nat.mul_le_mul_right (r^n) pos
    have h₂ := Nat.mul_le_mul_left (G^h) room
    have h₃ := Nat.mul_le_mul_left (G^h) g
    nlinarith only [h₁,h₂,h₃,pos]
  · intro t ht
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
    exact Nat.add_le_add_right (Nat.add_le_add (a i (finFunctionFinEquiv.symm k)) (b (finFunctionFinEquiv.symm k) j)) 1

theorem add {A B : Entries r n} (g : 8≤G) (a : Cap G A h) (b : Cap G B h) :
    Cap G (plus A B) (h+1) := by
  intro i j
  have pos : 1≤G^h := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul_left (G^h) g
  simp only [plus,Term.size,pow_succ]
  have := a i j
  have := b i j
  omega

theorem powers {A : Entries r n} (g : 8≤G) (room : 8*r^n≤G)
    (a : Cap G A h) (e : ℕ) : Cap G (power A e) (h+e) := by
  induction e with
  | zero => exact small .one rfl (by omega)
  | succ e ih => exact mult g room ih (a.mono (by omega) (Nat.le_add_right h e))

theorem raised {A : Entries r n} (g : 8≤G) (a : Cap G A h) : Cap G (lift A) h := by
  intro i j
  have pos : 1≤G^h := Nat.one_le_pow _ _ (by omega)
  unfold lift
  split
  · exact a _ _
  · exact pos

theorem companionCap {A : Entries r n} (g : 8≤G) (a : Cap G A h) :
    Cap G (companion A) (h+1) := by
  intro i j
  have pos : 1≤G^h := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul_left (G^h) g
  have := a (Fin.tail i) (Fin.tail j)
  rw [pow_succ]
  unfold companion
  split_ifs <;> simp only [Term.size] <;> omega

theorem stage (r n : ℕ) (hr : 2≤r) (g : 8≤G) (room : 8*r^n≤G) :
    let P := build r n
    let d := n*(2*r+5)
    (∀ l, Cap G (P.generator l) d) ∧ Cap G P.next d ∧ Cap G P.nextInv d := by
  induction n with
  | zero =>
    exact ⟨fun l => Fin.elim0 l,small .first rfl (by omega),small .reciprocal rfl (by omega)⟩
  | succ n ih =>
    have prior : 8*r^n≤G := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega : 0<r) (Nat.le_succ n))).trans room
    obtain ⟨gen,a,b⟩ := ih prior
    have y := companionCap g a
    have c := raised g b
    have yp := powers g room y (r-1)
    have yi := mult g room (add g yp (small .one rfl (by omega))) (c.mono (by omega) (by omega))
    have z := powers g room y (r+1)
    have next := mult g room z (c.mono (by omega) (by omega))
    have inv := add g (powers g room yi r) (yi.mono (by omega) (by omega))
    rw [Nat.add_mul,one_mul]
    refine ⟨?_,next.mono (by omega) (by omega),inv.mono (by omega) (by omega)⟩
    intro l
    cases l using Fin.cases with
    | zero => exact y.mono (by omega) (by omega)
    | succ k =>
      simp only [build,extend,Fin.cons_succ]
      exact (raised g (gen k)).mono (by omega) (by omega)

theorem wordCap (A : List (Entries r n)) (g : 8≤G) (room : 8*r^n≤G)
    (all : ∀ a ∈ A, Cap G a h) :
    Cap G (A.foldr product (scalar .one)) (h+A.length) := by
  induction A with
  | nil => exact small .one rfl (by omega)
  | cons a A ih =>
    have tailBound := ih fun b hb => all b (List.mem_cons_of_mem a hb)
    exact mult g room ((all a List.mem_cons_self).mono (by omega) (Nat.le_add_right h A.length)) tailBound

theorem iterCap {A : Entries r n} (g : 8≤G) (room : 8*r^n≤G) (a : Cap G A h) (q k : ℕ) :
    Cap G (iteratePower q A k) (h+q*k) := by
  induction k with
  | zero => simpa [iteratePower] using a
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact powers g room ih q

/--
---
conclusion: Lax641446.TowerExpressionSize.tree
---
A product sums at most the tower degree many pairs of expressions.
The factor r to the power n+3 covers a whole product, including the
addition nodes. Count the companion steps, the monomial factors and
the repeated field powers, charging the larger depth at each product.
-/
theorem tree (r n q k : ℕ) (hr : 2≤r) (j u : Index r n) :
    (coefficient (by omega : 0<r) q k j u).size ≤
      (r^(n+3))^(depth r n q k) := by
  let G := r^(n+3)
  have room : 8*r^n≤G := by
    unfold G
    rw [pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 3)
  have g : 8≤G := (Nat.le_mul_of_pos_right _ (by positivity)).trans room
  have gen := (stage r n hr g room).1
  have w : Cap G (word u) (n*(2*r+5)+r+n) := by
    unfold word
    have h := wordCap (List.ofFn fun i : Fin n => power ((build r n).generator i) (u i).val)
      (h:=n*(2*r+5)+r) g room
    rw [List.length_ofFn] at h
    apply h
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (powers g room (gen i) _).mono (by omega) (by omega)
  exact iterCap g room w q k j _

theorem stepCount (r n q : ℕ) (hr : 2≤r) (hq : r≤q) : steps r n q ≤ 4*n+4 := by
  have hN : 0<r^n := by positivity
  have hc : limit r n = n*r^(3*n+2) := by
    unfold limit allowance exponent
    rw [←Nat.succ_mul, show (r^n-1).succ = r^n by omega]
    rw [show 3*n+2=n+n+(n+1)+1 by omega,pow_add r (n+n+(n+1)) 1,pow_add r (n+n) (n+1),pow_add r n n]
    ring
  have bound : limit r n < r^(4*n+2) := by
    rw [hc,show 4*n+2=n+(3*n+2) by omega,pow_add r n (3*n+2)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self hr) (by positivity)
  have lt : limit r n+1 < q^(4*n+4) := by
    apply lt_of_le_of_lt (bound.trans_le (Nat.pow_le_pow_left hq _) : limit r n + 1 ≤ _)
    exact Nat.pow_lt_pow_right (hr.trans hq) (by omega)
  exact Nat.log_lt_of_lt_pow (by omega) lt

theorem square (n : ℕ) : (n+3)^2≤16*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 2]
    nlinarith [Nat.zero_le n,Nat.zero_le (n^2)]

/--
---
conclusion: Lax641446.TowerExpressionSize.expanded
---
The selected number of powers is at most 4n+4. For fixed field
size the logarithm of the expanded size is bounded by a constant
times the square of n+3, hence by a constant times the tower degree.
-/
theorem expanded (r n q : ℕ) (hr : 2≤r) (hq : r≤q) (j u : Index r n) :
    (coefficient (by omega : 0<r) q (steps r n q) j u).size ≤ 2^(charge r q*r^n) := by
  let c := 3*r+6+4*q
  have hd : depth r n q (steps r n q) ≤ c*(n+3) := by
    unfold depth c
    have := Nat.mul_le_mul_left q (stepCount r n q hr hq)
    nlinarith
  apply (Lax641446.TowerExpressionSize.tree r n q _ hr j u).trans
  rw [←pow_mul]
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=r)).le _).trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ r*((n+3)*(c*(n+3))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = r*c*(n+3)^2 := by ring
    _ ≤ r*c*(16*r^n) := Nat.mul_le_mul_left _ ((square n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)))
    _ = charge r q*r^n := by unfold charge c; ring

end Lax641446Proofs.TowerExpressionSize
