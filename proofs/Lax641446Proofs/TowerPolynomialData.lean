import Lax641446.TowerPolynomialData
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPolynomialData
open Polynomial Lax641446.TowerPolynomialData Lax641446.TowerCompanion
variable {F : Type} [Field F]

/--
---
conclusion: Lax641446.TowerPolynomialData.coefficient
---
Horner evaluation puts the head in the constant coefficient and shifts
the coefficients of the tail by one exponent.
-/
theorem coefficient (p : Dense F) (k : ℕ) : (Dense.poly p).coeff k=Dense.coeff p k := by
  induction p generalizing k with
  | nil => simp [Dense.poly,Dense.coeff]
  | cons c p ih => cases k <;> simp [Dense.poly,Dense.coeff,coeff_X_mul,ih]

/--
---
conclusion: Lax641446.TowerPolynomialData.first_degree
---
All entries before the first nonzero coefficient vanish. A nonzero
polynomial has a nonzero coefficient at its trailing degree, so that
degree is exactly the index found by the scan.
-/
theorem first_degree [DecidableEq F] (p : Dense F) (nonzero : Dense.poly p≠0) :
    Dense.first p=(Dense.poly p).natTrailingDegree := by
  let d := (Dense.poly p).natTrailingDegree
  have nz : Dense.coeff p d≠0 := Lax641446.TowerPolynomialData.coefficient p d ▸ (Dense.poly p).coeff_natTrailingDegree_ne_zero.mpr nonzero
  have lt : d<p.length := by
    by_contra! le
    simp [Dense.coeff,List.getElem?_eq_none le] at nz
  change p.findIdx (fun c => decide (c≠0))=d
  apply (List.findIdx_eq lt).mpr
  constructor
  · simpa [d,Dense.coeff,List.getElem?_eq_getElem lt] using nz
  · intro j hj
    have bound := hj.trans lt
    have z := coeff_eq_zero_of_lt_natTrailingDegree (p:=Dense.poly p) hj
    simpa [Lax641446.TowerPolynomialData.coefficient,Dense.coeff,List.getElem?_eq_getElem bound] using z

theorem poly_add (a b : Dense F) : Dense.poly (Dense.add a b)=Dense.poly a+Dense.poly b := by
  induction a generalizing b with
  | nil => simp [Dense.add,Dense.poly]
  | cons c a ih =>
    cases b with
    | nil => simp [Dense.add,Dense.poly]
    | cons d b => simp only [Dense.add,Dense.poly,ih,map_add]; ring

private theorem poly_scale (c : F) (a : Dense F) :
    Dense.poly (a.map (c*·))=C c*Dense.poly a := by
  induction a with
  | nil => simp [Dense.poly]
  | cons d a ih => simp only [List.map_cons,Dense.poly,ih,map_mul]; ring

theorem poly_neg (a : Dense F) : Dense.poly (Dense.neg a)= -Dense.poly a := by
  induction a with
  | nil => simp [Dense.neg,Dense.poly]
  | cons d a ih =>
    change C (-d)+X*Dense.poly (Dense.neg a)= -(C d+X*Dense.poly a)
    rw [ih,map_neg]; ring

theorem poly_mul (a b : Dense F) : Dense.poly (Dense.mul a b)=Dense.poly a*Dense.poly b := by
  induction a with
  | nil => simp [Dense.mul,Dense.poly]
  | cons c a ih => simp only [Dense.mul,poly_add,poly_scale,Dense.poly,ih,map_zero,zero_add]; ring

theorem poly_pow (a : Dense F) (n : ℕ) : Dense.poly (Dense.pow a n)=(Dense.poly a)^n := by
  induction n with
  | zero => simp [Dense.pow,Dense.poly]
  | succ n ih => rw [Dense.pow,poly_mul,ih,pow_succ]

private theorem denom_ne (a : Fraction F) (h : a.valid) :
    algebraMap (Polynomial F) (RatFunc F) (Dense.poly a.den)≠0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr h

theorem add_spec (a b : Fraction F) (A : a.valid) (B : b.valid) :
    (a.add b).valid ∧ (a.add b).value=a.value+b.value := by
  constructor
  · change Dense.poly (Dense.mul a.den b.den)≠0
    rw [poly_mul]; exact mul_ne_zero A B
  · simp only [Fraction.value,Fraction.add,poly_add,poly_mul,map_add,map_mul]
    field_simp [denom_ne a A,denom_ne b B]

theorem mul_spec (a b : Fraction F) (A : a.valid) (B : b.valid) :
    (a.mul b).valid ∧ (a.mul b).value=a.value*b.value := by
  constructor
  · change Dense.poly (Dense.mul a.den b.den)≠0
    rw [poly_mul]; exact mul_ne_zero A B
  · simp only [Fraction.value,Fraction.mul,poly_mul,map_mul,mul_div_mul_comm]

theorem neg_spec (a : Fraction F) (A : a.valid) :
    a.neg.valid ∧ a.neg.value= -a.value := by
  refine ⟨A,?_⟩
  simp only [Fraction.value,Fraction.neg,poly_neg,map_neg,neg_div]

theorem pow_spec (a : Fraction F) (A : a.valid) (k : ℕ) :
    (a.pow k).valid ∧ (a.pow k).value=a.value^k := by
  constructor
  · change Dense.poly (Dense.pow a.den k)≠0
    rw [poly_pow]; exact pow_ne_zero k A
  · simp only [Fraction.value,Fraction.pow,poly_pow,map_pow,div_pow]

theorem inv_spec (a : Fraction F) (nz : a.value≠0) :
    a.inv.valid ∧ a.inv.value=a.value⁻¹ := by
  constructor
  · intro z; apply nz; simp [Fraction.value,show Dense.poly a.num=0 from z]
  · simp [Fraction.inv,Fraction.value,inv_div]

theorem natural_spec (p : Dense F) : (Fraction.natural p).valid ∧
    (Fraction.natural p).value=algebraMap (Polynomial F) (RatFunc F) (Dense.poly p) := by
  simp [Fraction.natural,Fraction.valid,Fraction.value,Dense.poly]

/--
---
conclusion: Lax641446.TowerPolynomialData.evaluate
---
Evaluate each ring operation on unreduced numerator and denominator
lists. Denominators multiply under addition and multiplication and
stay unchanged under negation, so validity is preserved.
-/
theorem evaluate (a b : Fraction F) (A : a.valid) (B : b.valid) (t : Term) :
    (Fraction.run a b t).valid ∧ (Fraction.run a b t).value=Term.value a.value b.value t := by
  induction t with
  | zero => simpa [Fraction.run,Term.value,Dense.poly] using natural_spec ([] : Dense F)
  | one => simpa [Fraction.run,Term.value,Dense.poly] using natural_spec ([1] : Dense F)
  | first => exact ⟨A,rfl⟩
  | reciprocal => exact ⟨B,rfl⟩
  | add x y ih jh =>
    obtain ⟨v,h⟩ := add_spec _ _ ih.1 jh.1
    exact ⟨v,h.trans (congrArg₂ (·+·) ih.2 jh.2)⟩
  | neg x ih => exact ⟨(neg_spec _ ih.1).1,(neg_spec _ ih.1).2.trans (congrArg Neg.neg ih.2)⟩
  | mul x y ih jh =>
    obtain ⟨v,h⟩ := mul_spec _ _ ih.1 jh.1
    exact ⟨v,h.trans (congrArg₂ (·*·) ih.2 jh.2)⟩

theorem length_add (a b : Dense F) : (Dense.add a b).length=max a.length b.length := by
  induction a generalizing b with
  | nil => simp [Dense.add]
  | cons c a ih => cases b <;> simp [Dense.add,ih,Nat.succ_max_succ]

theorem length_mul (a b : Dense F) : (Dense.mul a b).length≤a.length+b.length := by
  induction a with
  | nil => simp [Dense.mul]
  | cons c a ih => simp only [Dense.mul,length_add,List.length_map,List.length_cons]; omega

theorem height_add (a b : Fraction F) : (a.add b).height≤a.height+b.height := by
  simp only [Fraction.height,Fraction.add,length_add]
  have := length_mul a.num b.den
  have := length_mul b.num a.den
  have := length_mul a.den b.den
  omega

theorem height_mul (a b : Fraction F) : (a.mul b).height≤a.height+b.height := by
  simp only [Fraction.height,Fraction.mul]
  have := length_mul a.num b.num
  have := length_mul a.den b.den
  omega

/--
---
conclusion: Lax641446.TowerPolynomialData.height
---
Adding two dense polynomials takes the longer length, and multiplying
them adds their lengths as an upper bound. Each emitted numerator and
denominator therefore has length at most the expression size times the
maximum input length or 1.
-/
theorem height (a b : Fraction F) (t : Term) :
    (Fraction.run a b t).height≤t.size*max 1 (max a.height b.height) := by
  let m := max 1 (max a.height b.height)
  have one : 1≤m := le_max_left _ _
  change (Fraction.run a b t).height≤t.size*m
  induction t with
  | zero | one => change 1≤1*m; simpa using one
  | first => simpa only [Term.size,Fraction.run,one_mul,m] using ((le_max_left a.height b.height).trans (le_max_right 1 _))
  | reciprocal => simpa only [Term.size,Fraction.run,one_mul,m] using ((le_max_right a.height b.height).trans (le_max_right 1 _))
  | add x y ih jh =>
    refine (height_add _ _).trans ?_
    simp only [Term.size,Nat.add_mul,Nat.one_mul]; omega
  | neg x ih =>
    have eq : (Fraction.run a b x).neg.height=(Fraction.run a b x).height := by simp [Fraction.neg,Fraction.height,Dense.neg]
    change (Fraction.run a b x).neg.height≤_
    rw [eq]; simp only [Term.size,Nat.add_mul,Nat.one_mul]; omega
  | mul x y ih jh =>
    refine (height_mul _ _).trans ?_
    simp only [Term.size,Nat.add_mul,Nat.one_mul]; omega

end Lax641446Proofs.TowerPolynomialData
