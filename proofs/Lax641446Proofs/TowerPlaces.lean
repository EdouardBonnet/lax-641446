import Lax641446.TowerPlaces
import Mathlib.Tactic

namespace Lax641446Proofs.TowerPlaces
open Lax641446.TowerIntegral Lax641446.TowerInfinity Lax641446.TowerPlaces
noncomputable section
variable {K : Type} [Field K]

private theorem fraction {F : Type} [Field F] (r : ℕ) (pos : 0<r) (x : F) :
    rhs r x=x^(r+1)/(x^r+x) := by
  by_cases nz : x=0
  · subst x; simp [rhs,pos.ne']
  have eq : (x⁻¹)^r+x⁻¹=(x^r+x)/x^(r+1) := by rw [inv_pow,pow_succ]; field_simp; ring
  rw [rhs,eq,inv_div]

private theorem inverse_image (u : (PowerSeries K)ˣ) :
    incl K (↑(u⁻¹) : PowerSeries K)=(incl K (u : PowerSeries K))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul,Units.inv_mul, map_one]

private theorem nz_image {x : PowerSeries K} (nz : x≠0) : incl K x≠0 :=
  (map_ne_zero_iff (incl K) (IsFractionRing.injective (PowerSeries K) (LaurentSeries K))).mpr nz

/--
---
conclusion: Lax641446.TowerPlaces.small
---
At zero the element 1 plus x to the r minus 1 is a unit. Factoring the
additive polynomial and using this unit in both quotients gives the
order of the next right side and the integral reciprocal difference.
-/
theorem small (r : ℕ) (large : 1<r) (x : PowerSeries K) (zero : x.constantCoeff=0) (nz : x≠0) :
    ∃ b u : PowerSeries K, rhs r (incl K x)=incl K b ∧ b.order=r • x.order ∧
      (x^r+x).order=x.order ∧ (incl K x)⁻¹-((incl K x)^r+incl K x)⁻¹=incl K u := by
  obtain ⟨k,rfl⟩ : ∃ k,r=k+2 := ⟨r-2,by omega⟩
  let U := 1+x^(k+1)
  have unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [U,zero])
  let v := unit.unit
  have vu : (v : PowerSeries K)=U := unit.unit_spec
  let z := incl K x
  let q := incl K U
  have z0 : z≠0 := nz_image nz
  have q0 : q≠0 := nz_image unit.ne_zero
  have factor : x^(k+2)+x=x*U := by dsimp [U]; rw [show k+2=(k+1)+1 by rfl,pow_succ]; ring
  have F : z^(k+2)+z=z*q := by simpa only [z,q,map_pow,map_add,map_mul] using congrArg (incl K) factor
  have qi : incl K (↑(v⁻¹) : PowerSeries K)=q⁻¹ := (inverse_image v).trans (by rw [vu])
  refine ⟨x^(k+2)*(↑(v⁻¹) : PowerSeries K),x^k*(↑(v⁻¹) : PowerSeries K),?_,?_,?_,?_⟩
  · rw [fraction _ (by omega) z,F,map_mul,map_pow,qi]; change z^((k+2)+1)/(z*q)=z^(k+2)*q⁻¹
    rw [pow_succ]; field_simp
  · rw [PowerSeries.order_mul,PowerSeries.order_pow,PowerSeries.order_zero_of_unit (v⁻¹).isUnit,add_zero]
  · rw [factor,PowerSeries.order_mul,PowerSeries.order_zero_of_unit unit,add_zero]
  · rw [F,map_mul,map_pow,qi]; change z⁻¹-(z*q)⁻¹=z^k*q⁻¹
    have qeq : q=1+z^(k+1) := by simp [q,U,z]
    field_simp [z0,q0]; rw [qeq,pow_succ]; ring

private theorem fixed_shift (r : ℕ) (c : K) (fixed : c^r=c) (v : LaurentSeries K) :
    (constant c/v)^r+constant c/v=constant c/(rhs r v) := by
  have lift : (constant c)^r=constant c := by simp only [constant,← map_pow,fixed]
  rw [div_pow,lift]; simp only [rhs,div_eq_mul_inv,inv_inv,inv_pow]; ring

/--
---
conclusion: Lax641446.TowerPlaces.first
---
Expanding the numerator at a Frobenius-fixed residue gives its square
plus the residue times the additive polynomial plus the old numerator.
The latter two terms give integral contributions after division.
-/
theorem first [CharP K 2] (s : ℕ) (positive : 0<s) (α : K) (fixed : α^(2^s)=α)
    (e : PowerSeries K) (zero : e.constantCoeff=0) (nz : e≠0) (previous : LaurentSeries K)
    (step : (incl K e)^(2^s)+incl K e=rhs (2^s) previous) :
    let c := constant (α^2)
    let g := c/previous
    samePart (rhs (2^s) (constant α+incl K e)) (g^(2^s)+g) := by
  let r := 2^s
  let a := constant α
  let t := incl K e
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have : CharP (LaurentSeries K) 2 := IsFractionRing.charP_of_isFractionRing (PowerSeries K) 2
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  obtain ⟨b,_,hb,_,ord,_⟩ := Lax641446.TowerPlaces.small r large e zero nz
  have snz : e^r+e≠0 := PowerSeries.order_eq_top.not.mp (ord ▸ PowerSeries.order_eq_top.not.mpr nz)
  have den : t^r+t≠0 := by simpa only [t,map_add,map_pow] using nz_image snz
  have af : a^r=a := by simp only [a,constant,←map_pow,r,fixed]
  have add : (a+t)^r=a+t^r := (add_pow_char_pow a t 2 s).trans (by rw [af])
  have d : (a+t)^r+(a+t)=t^r+t := by rw [add]; linear_combination CharTwo.add_self_eq_zero a
  have sf : (α^2)^r=α^2 := by rw [pow_right_comm,fixed]
  change samePart (rhs r (a+t)) ((constant (α^2)/previous)^r+constant (α^2)/previous)
  rw [fixed_shift r _ sf,←step]
  refine ⟨PowerSeries.C α+b,?_⟩
  rw [map_add,←hb,fraction r (by omega) (a+t),fraction r (by omega) (incl K e),d]
  change (a+t)^(r+1)/(t^r+t)=constant (α^2)/(t^r+t)+(a+t^(r+1)/(t^r+t))
  have a2 : constant (α^2)=a^2 := by simp [a,constant]
  rw [a2,pow_succ,add,pow_succ]; field_simp [den]; ring

/--
---
conclusion: Lax641446.TowerPlaces.descend
---
At a pole with principal part c/x its inverse is x times an integral
unit. The reciprocal difference at this inverse makes f(y)-y integral.
Applying the same difference at x advances the principal part to the
previous variable, using the tower equation.
-/
theorem descend (r : ℕ) (large : 1<r) (c : K) (nonzero : c≠0) (fixed : c^r=c)
    (x : PowerSeries K) (zero : x.constantCoeff=0) (nz : x≠0) (y previous : LaurentSeries K)
    (part : samePart y (constant c/incl K x)) (step : (incl K x)^r+incl K x=rhs r previous) :
    let g := constant c/previous
    samePart (rhs r y) (g^r+g) := by
  obtain ⟨h,yh⟩ := part
  let U := PowerSeries.C c+x*h
  have unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [U,zero] using nonzero.isUnit)
  let v := unit.unit
  let b := x*(↑(v⁻¹) : PowerSeries K)
  have b0 : b.constantCoeff=0 := by simp [b,zero]
  have bnz : b≠0 := mul_ne_zero nz (v⁻¹).ne_zero
  have z0 := nz_image nz
  have vu : (v : PowerSeries K)=U := unit.unit_spec
  have inv : y⁻¹=incl K b := by
    rw [show incl K b=incl K x*(incl K U)⁻¹ by rw [show b=x*(↑(v⁻¹) : PowerSeries K) by rfl,map_mul,inverse_image,vu]]
    have eq : y=incl K U/incl K x := by rw [yh]; simp only [U,map_add,map_mul,constant]; field_simp
    rw [eq,inv_div,div_eq_mul_inv]
  obtain ⟨_,u,_,_,_,hu⟩ := Lax641446.TowerPlaces.small r large b b0 bnz
  rw [←inv,inv_inv,←rhs] at hu
  obtain ⟨_,w,_,_,_,hw⟩ := Lax641446.TowerPlaces.small r large x zero nz
  change samePart (rhs r y) ((constant c/previous)^r+constant c/previous)
  rw [fixed_shift r c fixed,←step]
  refine ⟨PowerSeries.C c*w+h-u,?_⟩
  simp only [map_sub,map_add,map_mul,←hw,←hu,constant,div_eq_mul_inv] at *
  linear_combination yh

/--
---
conclusion: Lax641446.TowerPlaces.branches
---
The shifted polynomial factors over the lifted integral solutions. The
coordinate of its root in each factor differs from the shift by the
corresponding power series.
-/
theorem branches [CharP K 2] [IsAlgClosed K] (s : ℕ) (positive : 0<s) (x g : LaurentSeries K)
    (shift : samePart (rhs (2^s) x) (g^(2^s)+g)) :
    ∃ e : AdjoinRoot (nextPolynomial (2^s) x) ≃ₐ[LaurentSeries K] (Fin (2^s) → LaurentSeries K),
      ∀ i, samePart (e (AdjoinRoot.root (nextPolynomial (2^s) x)) i) g := by
  obtain ⟨b,eq⟩ := shift
  have p : nextPolynomial (2^s) x=Lax641446.TowerSplit.shifted s g b := by
    unfold nextPolynomial Lax641446.TowerSplit.shifted; rw [eq]; ring_nf
  rw [p]
  obtain ⟨y,e,h⟩ := Lax641446.TowerSplit.factor s positive g b
  exact ⟨e,fun i => ⟨y i,((h i).2).trans (add_comm ..)⟩⟩

/--
---
conclusion: Lax641446.TowerPlaces.ordinary
---
Outside the zero set of the residue additive polynomial, the denominator
is a unit. The next right side has nonzero residue, so every successor
again belongs to the same ordinary case.
-/
theorem ordinary (r : ℕ) (large : 1<r) (x : PowerSeries K) (outside : x.constantCoeff^r+x.constantCoeff≠0) :
    ∃ b : PowerSeries K, rhs r (incl K x)=incl K b ∧ b.constantCoeff≠0 ∧
      ∀ y : PowerSeries K, y^r+y=b → y.constantCoeff^r+y.constantCoeff≠0 := by
  let U := x^r+x
  have cx : x.constantCoeff≠0 := by intro eq; apply outside; simp [eq,show r≠0 by omega]
  have unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [U] using outside.isUnit)
  let v := unit.unit
  let b := x^(r+1)*(↑(v⁻¹):PowerSeries K)
  have residue : b.constantCoeff≠0 := by
    rw [show b=x^(r+1)*(↑(v⁻¹) : PowerSeries K) by rfl,map_mul,map_pow]
    exact mul_ne_zero (pow_ne_zero _ cx) (PowerSeries.isUnit_iff_constantCoeff.mp (v⁻¹).isUnit).ne_zero
  refine ⟨b,?_,residue,fun y hy => ?_⟩
  · rw [fraction r (by omega),show b=x^(r+1)*(↑(v⁻¹) : PowerSeries K) by rfl,map_mul,map_pow,inverse_image,unit.unit_spec]
    simp only [U,map_add,map_pow,div_eq_mul_inv]
  · simpa only [←hy,map_add,map_pow] using residue

/--
---
conclusion: Lax641446.TowerPlaces.at_residue
---
The additive denominator at the translated residue equals the additive
polynomial at the small variable. The numerator is a unit, so the
reciprocal of the right side has precisely the order of that variable.
-/
theorem at_residue [CharP K 2] (s : ℕ) (positive : 0<s) (α : K) (fixed : α^(2^s)=α) (nonzero : α≠0)
    (x : PowerSeries K) (zero : x.constantCoeff=0) (nz : x≠0) :
    ∃ b : PowerSeries K, b.order=x.order ∧
      (rhs (2^s) (constant α+incl K x))⁻¹=incl K b := by
  let r := 2^s
  let a := PowerSeries.C α
  let U := (a+x)^(r+1)
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have unit : IsUnit U := PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [U,a,zero] using (pow_ne_zero (r+1) nonzero).isUnit)
  let v := unit.unit
  have pos : 1<r := one_lt_pow₀ (by decide) positive.ne'
  obtain ⟨_,_,_,_,ord,_⟩ := Lax641446.TowerPlaces.small r pos x zero nz
  refine ⟨(x^r+x)*(↑(v⁻¹) : PowerSeries K),by rw [PowerSeries.order_mul,ord,PowerSeries.order_zero_of_unit (v⁻¹).isUnit,add_zero],?_⟩
  have af : a^r=a := by simp only [a,r,←map_pow,fixed]
  have den : (a+x)^r+(a+x)=x^r+x := by rw [add_pow_char_pow a x 2 s,af]; linear_combination CharTwo.add_self_eq_zero a
  change (rhs r (incl K a+incl K x))⁻¹=_
  rw [←map_add,fraction r (by omega),inv_div,map_mul,inverse_image,unit.unit_spec]
  simp only [U,div_eq_mul_inv,←map_pow,←map_add,den]

/--
---
conclusion: Lax641446.TowerPlaces.zero_run
---
Starting with a uniformizer, each zero-residue successor multiplies the
order by r. The recurrence also prevents a successor from vanishing.
-/
theorem zero_run (r : ℕ) (large : 1<r) (n : ℕ) (x : ℕ → PowerSeries K) (initial : (x 0).order=1)
    (zero : ∀ j, j≤n → (x j).constantCoeff=0)
    (step : ∀ j, j<n → (incl K (x (j+1)))^r+incl K (x (j+1))=rhs r (incl K (x j))) :
    ∀ j, j≤n → (x j).order=(r^j : ℕ) := by
  intro j hj
  induction j with
  | zero => simpa using initial
  | succ j ih =>
    have prev := ih (by omega)
    have nx : x j≠0 := PowerSeries.order_eq_top.not.mp (by rw [prev]; simp)
    obtain ⟨b,_,hb,bo,_,_⟩ := Lax641446.TowerPlaces.small r large (x j) (zero j (by omega)) nx
    have eq : (x (j+1))^r+x (j+1)=b := by
      apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      rw [map_add,map_pow]; exact (step j (by omega)).trans hb
    have finite : b.order=(r^(j+1):ℕ) := by rw [bo,prev,nsmul_eq_mul,pow_succ]; push_cast; ring
    have bnz : b≠0 := PowerSeries.order_eq_top.not.mp (by rw [finite]; simp)
    have nnz : x (j+1)≠0 := by intro h; apply bnz; rw [←eq,h]; simp [show r≠0 by omega]
    obtain ⟨_,_,_,_,ord,_⟩ := Lax641446.TowerPlaces.small r large (x (j+1)) (zero _ hj) nnz
    rw [←ord,eq,finite]

private theorem root_part [CharP K 2] (s : ℕ) (positive : 0<s) (y g : LaurentSeries K)
    (shift : samePart (y^(2^s)+y) (g^(2^s)+g)) : samePart y g := by
  let r := 2^s
  let v := y-g
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (f:=PowerSeries.C) PowerSeries.C_injective 2
  have : CharP (LaurentSeries K) 2 := IsFractionRing.charP_of_isFractionRing (PowerSeries K) 2
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  obtain ⟨b,hb⟩ := shift
  have eq : v^r+v=incl K b := by
    rw [show v=y-g by rfl,sub_pow_char_pow y g s]
    linear_combination hb
  open Polynomial in
  have integral : IsIntegral (PowerSeries K) v := by
    let p : Polynomial (PowerSeries K) := X^r+(X-C b)
    have low : (X-C b).natDegree<r := (natDegree_sub_le ..).trans_lt (by simpa using large)
    have low' := Polynomial.degree_lt_degree (show (X-C b).natDegree<(X^r : Polynomial (PowerSeries K)).natDegree by rwa [natDegree_X_pow])
    rw [degree_X_pow] at low'
    refine ⟨p,monic_X_pow_add low',?_⟩
    simp only [p,eval₂_add,eval₂_pow,eval₂_X,eval₂_sub,eval₂_C]
    change v^r+(v-incl K b)=0
    linear_combination eq
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  refine ⟨a,?_⟩
  change incl K a=y-g at ha
  linear_combination -ha

/--
---
conclusion: Lax641446.TowerPlaces.descend_run
---
Induct along every finite prefix of a descending branch. The shifted
equation has integral right side, so each root minus its shift satisfies
a monic integral equation and belongs to the power-series ring.
-/
theorem descend_run [CharP K 2] (s : ℕ) (positive : 0<s) (c : K) (nonzero : c≠0) (fixed : c^(2^s)=c)
    (n : ℕ) (x : ℕ → PowerSeries K) (y : ℕ → LaurentSeries K) (initial : samePart (y 0) (constant c/incl K (x 0)))
    (zero : ∀ j, j<n → (x j).constantCoeff=0) (nz : ∀ j, j<n → x j≠0)
    (back : ∀ j, j<n → (incl K (x j))^(2^s)+incl K (x j)=rhs (2^s) (incl K (x (j+1))))
    (step : ∀ j, j<n → (y (j+1))^(2^s)+y (j+1)=rhs (2^s) (y j)) :
    ∀ j, j≤n → samePart (y j) (constant c/incl K (x j)) := by
  intro j hj
  induction j with
  | zero => exact initial
  | succ j ih =>
    have h : j<n := by omega
    apply root_part s positive
    rw [step j h]
    exact Lax641446.TowerPlaces.descend (2^s) (one_lt_pow₀ (by decide) positive.ne') c nonzero fixed
      (x j) (zero j h) (nz j h) (y j) (incl K (x (j+1))) (ih (by omega)) (back j h)

end
end Lax641446Proofs.TowerPlaces
