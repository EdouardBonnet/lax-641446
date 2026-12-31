import Lax641446.TowerAlgorithmBounds
import Mathlib.Tactic

namespace Lax641446Proofs.TowerAlgorithmBounds
open Lax641446.TowerAlgorithmBounds

/--
---
conclusion: Lax641446.TowerAlgorithmBounds.constant_roots
---
The difference between the Frobenius image of a root and the root
is fixed by the r-power map. It is fixed by every iterate, including
the current field Frobenius. Its two appearances cancel in characteristic 2.
-/
theorem constant_roots {k : Type} [Field k] [CharP k 2] (s e : ℕ) (x : k)
    (fixed : (x^(2^s)+x)^((2^s)^e)=x^(2^s)+x) :
    x^(((2^s)^e)^2)=x := by
  let r := 2^s
  let Q := r^e
  let δ := x^Q+x
  have plus (u v : k) : (u+v)^Q=u^Q+v^Q := by
    dsimp [Q,r]; rw [←pow_mul,add_pow_expChar_pow]
  have comm : (x^r)^Q=(x^Q)^r := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have fix : δ^r=δ := by
    change _=x^Q+x
    change (x^r+x)^Q=x^r+x at fixed
    rw [plus,comm] at fixed
    change (x^Q+x)^(2^s)=_
    rw [add_pow_expChar_pow]
    change (x^Q)^r+x^r=x^Q+x
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) fixed
  have iterate (h : ℕ) : δ^(r^h)=δ := by
    induction h with
    | zero => simp
    | succ h ih => rw [pow_succ,pow_mul,ih,fix]
  have twice := iterate e
  change (x^Q+x)^Q=x^Q+x at twice
  rw [plus,add_comm (x^Q) x,add_left_inj] at twice
  change x^(Q^2)=x
  simpa only [sq,pow_mul] using twice

private theorem level_small (r n : ℕ) (base : 2≤r) : n+1≤r^n :=
  (show n<2^n from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left base _)

/--
---
conclusion: Lax641446.TowerAlgorithmBounds.windows
---
The number of levels plus 1 is at most the degree. Substitute this
bound in the stated monomial shift, denominator window and final
coefficient precision.
-/
theorem windows (r n c : ℕ) (base : 2≤r) :
    let N := r^n
    monomialShift r n N≤2*r*N^3 ∧ window r n N≤(5*r+1)*N^4 ∧
      finalPrecision c r n N≤c*(6*r+4)*N^6 := by
  let N := r^n
  have small : n+1≤N := level_small r n base
  have pos : 1≤N := by omega
  have hn : n+2≤2*N := by omega
  have shift : monomialShift r n N≤2*r*N^3 := calc
    _ ≤ 2*N*r*N^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r hn)
    _ = _ := by ring
  have h4 : 1≤N^4 := Nat.one_le_pow _ _ pos
  have h14 : N≤N^4 := by simpa only [pow_one] using (Nat.pow_le_pow_right pos (by decide : 1≤4))
  have H : window r n N≤(5*r+1)*N^4 := calc
    _ ≤ (2*N)*(2*r*N^3)+(r+1) := Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le _ _) shift) _
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (r+1) h4]
  refine ⟨shift,H,?_⟩
  have h : window r n N+(r+1)+(n+2)≤(6*r+4)*N^4 := by
    nlinarith [Nat.mul_le_mul_left (r+1) h4]
  exact (Nat.mul_le_mul_right (N^2) (Nat.mul_le_mul_left c h)).trans_eq (by ring)

private theorem steps (K H D L : ℕ) (base : 2≤K) (shift : H+D≤K) (initial : L≤K) (j : ℕ) :
    backward K H D L j≤K^(3*j+1) := by
  induction j with
  | zero => simpa [backward] using initial
  | succ j ih =>
    let U := K^(3*j+1)
    have hK : K≤U := by simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0<K) (by omega : 1≤3*j+1))
    have grow : 3≤K^2 := by nlinarith
    calc
      backward K H D L (j+1) ≤ K*(3*U) := by
        apply Nat.mul_le_mul_left; change backward K H D L j≤U at ih; omega
      _ ≤ K*(K^2*U) := Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ grow)
      _ = K^(3*(j+1)+1) := by
        dsimp [U]; rw [show 3*(j+1)+1=3+(3*j+1) by omega,pow_add]; ring

private theorem level_square (n : ℕ) : (n+1)^2≤4*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases n with _|_|n
    · decide
    · decide
    · change (n+3)^2≤4*2^(n+2) at ih
      change (n+4)^2≤4*2^((n+2)+1)
      calc
        (n+4)^2 ≤ 2*(n+3)^2 := (Nat.le_add_right _ (n^2+4*n+2)).trans_eq (by ring)
        _ ≤ 2*(4*2^(n+2)) := Nat.mul_le_mul_left 2 ih
        _ = _ := by rw [pow_succ (2:ℕ) (n+2)]; ring

/--
---
conclusion: Lax641446.TowerAlgorithmBounds.precision
---
The chosen power majorizes the final precision and both shifts.
Each backward step costs at most 3 additional powers of this base.
Since the square of the number of levels grows at most as 4 times
the tower degree, every resulting budget is singly exponential.
-/
theorem precision (r n a c : ℕ) (base : 2≤r) (coefficient : 1≤c)
    (exponent : c*(6*r+4)+6≤a) :
    let N := r^n
    let K := (2*N)^a
    let H := window r n N
    let L := finalPrecision c r n N
    ∀ j≤n, backward K H (r+1) L j≤(2*N)^(3*a*(n+1)) ∧
      (2*N)^(3*a*(n+1))≤2^(12*a*r*N) := by
  let N := r^n
  let K := (2*N)^a
  let H := window r n N
  let L := finalPrecision c r n N
  let A := c*(6*r+4)
  have Npos : 1≤N := Nat.one_le_pow _ _ (by omega)
  have big : 2≤2*N := by omega
  have kbig : 2≤K := by
    exact big.trans (by change 2*N≤(2*N)^a; simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0<2*N) (by omega : 1≤a)))
  have coeffbound : A≤(2*N)^A := by
    exact (show A<2^A from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left big _)
  have cap : A*N^6≤K := calc
    A*N^6 ≤ (2*N)^A*(2*N)^6 := Nat.mul_le_mul coeffbound (Nat.pow_le_pow_left (by omega) _)
    _ = (2*N)^(A+6) := (pow_add _ _ _).symm
    _ ≤ K := Nat.pow_le_pow_right (by omega) exponent
  obtain ⟨_,hH,hL⟩ := Lax641446.TowerAlgorithmBounds.windows r n c base
  have endcap : L≤K := hL.trans cap
  have shift : H+(r+1)≤K := by
    apply le_trans _ endcap
    change H+(r+1)≤c*(H+(r+1)+(n+2))*N^2
    have sub : H+(r+1)≤c*(H+(r+1)+(n+2)) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ coefficient)
    exact sub.trans (Nat.le_mul_of_pos_right _ (by positivity))
  change ∀ j≤n, backward K H (r+1) L j≤(2*N)^(3*a*(n+1)) ∧ (2*N)^(3*a*(n+1))≤2^(12*a*r*N)
  intro j hj
  refine ⟨?_,?_⟩
  · calc
      backward K H (r+1) L j ≤ K^(3*j+1) := steps _ _ _ _ kbig shift endcap _
      _ = (2*N)^(a*(3*j+1)) := (pow_mul _ _ _).symm
      _ ≤ (2*N)^(3*a*(n+1)) := Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_left (3*a) hj])
  · have rb : r≤2^r := (show r<2^r from Nat.lt_two_pow_self).le
    have nb : N≤2^(r*n) := (Nat.pow_le_pow_left rb n).trans_eq (pow_mul 2 r n).symm
    have b : 2*N≤2^(r*n+1) := by rw [pow_succ]; omega
    have sqN : (n+1)^2≤4*N := (level_square n).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left base n))
    calc
      (2*N)^(3*a*(n+1)) ≤ (2^(r*n+1))^(3*a*(n+1)) := Nat.pow_le_pow_left b _
      _ = 2^((r*n+1)*(3*a*(n+1))) := (pow_mul _ _ _).symm
      _ ≤ 2^(12*a*r*N) := by
        apply Nat.pow_le_pow_right (by decide)
        have h : r*n+1≤r*(n+1) := by nlinarith
        calc
          _ ≤ (r*(n+1))*(3*a*(n+1)) := Nat.mul_le_mul_right _ h
          _ = (3*a*r)*(n+1)^2 := by ring
          _ ≤ (3*a*r)*(4*N) := Nat.mul_le_mul_left _ sqN
          _ = _ := by ring

end Lax641446Proofs.TowerAlgorithmBounds
