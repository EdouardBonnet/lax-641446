import Lax641446.TowerRationalFiber
import Mathlib.Tactic

namespace Lax641446Proofs.TowerRationalFiber
open Lax641446.TowerField Lax641446.TowerParameter Lax641446.TowerIntegral
open Lax641446.TowerNormPolynomial Lax641446.TowerGoodFiber Lax641446.TowerRationalFiber
open Lax641446.TowerPoints Polynomial
open scoped Classical BigOperators TensorProduct
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [CharP F 2] [Field k] [Algebra F k]

private theorem ground_root (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (a : F) (ha : a∈good F s) (c : k) (hc : c^(2^s)+c=algebraMap F k (rhs F s a)) :
    ∃ b∈successors F s a, algebraMap F k b=c := by
  let r := 2^s
  let ι := algebraMap F k
  let p : Polynomial k := X^r + (X-C (ι (rhs F s a)))
  have large : 1<r := one_lt_pow₀ (by decide) positive.ne'
  have low : (X-C (ι (rhs F s a))).natDegree<r := (natDegree_sub_le ..).trans_lt (by simpa using large)
  have degree : p.natDegree=r := by
    rw [show p=X^r + (X-C (ι (rhs F s a))) by rfl,natDegree_add_eq_left_of_natDegree_lt (by simpa using low),natDegree_X_pow]
  have nz : p≠0 := fun h => by simp [h] at degree; omega
  have root (x : k) : p.IsRoot x ↔ x^r+x=ι (rhs F s a) := by
    simp only [Polynomial.IsRoot,p,eval_add,eval_pow,eval_X,eval_sub,eval_C,←add_sub_assoc,sub_eq_zero]
  let S := (successors F s a).image ι
  have inside : S⊆p.roots.toFinset := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    have hb' : b^r+b=rhs F s a := (Finset.mem_filter.mp hb).2
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ((root _).mpr (by simpa only [←map_pow,←map_add] using congrArg ι hb')))
  have card : S.card=r := (Finset.card_image_of_injective _ ι.injective).trans
    (((Lax641446.TowerPoints.split F s positive size).2 a ha).1)
  have bound : p.roots.toFinset.card≤p.natDegree := card_le_degree_of_subset_roots (fun _ h => Multiset.mem_toFinset.mp h)
  have full : S=p.roots.toFinset := Finset.eq_of_subset_of_card_le inside (by rw [card,←degree]; exact bound)
  have hm : c∈S := full ▸ Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ((root _).mpr hc))
  exact Finset.mem_image.mp hm

private theorem residue_step (r : ℕ) (positive : 0<r) (x y : PowerSeries k)
    (outside : x.constantCoeff^r+x.constantCoeff≠0)
    (eq : (incl k y)^r+incl k y=Lax641446.TowerInfinity.rhs r (incl k x)) :
    y.constantCoeff^r+y.constantCoeff=x.constantCoeff^(r+1)/(x.constantCoeff^r+x.constantCoeff) := by
  let j := incl k
  let v := j x
  have vn : v≠0 := by
    intro h
    have x0 : x=0 := (map_eq_zero_iff j (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).mp h
    simp [x0,positive.ne'] at outside
  have hr : v⁻¹^r+v⁻¹=(v^r+v)/v^(r+1) := by rw [inv_pow,pow_succ]; field_simp; ring
  have den : j (x^r+x)≠0 := (map_ne_zero_iff j (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).mpr
    (fun h => outside (by simpa only [map_add,map_pow,map_zero] using congrArg PowerSeries.constantCoeff h))
  have div : j (y^r+y) = j (x^(r+1))/j (x^r+x) := by
    simpa only [j,map_add,map_pow,Lax641446.TowerInfinity.rhs,
      show ((incl k x)⁻¹)^r+(incl k x)⁻¹=((incl k x)^r+incl k x)/(incl k x)^(r+1) from hr,inv_div] using eq
  have prod : (y^r+y)*(x^r+x)=x^(r+1) := IsFractionRing.injective (PowerSeries k) (LaurentSeries k)
    (by rw [map_mul]; exact (eq_div_iff den).mp div)
  apply (eq_div_iff outside).mpr
  simpa only [map_mul,map_add,map_pow] using congrArg PowerSeries.constantCoeff prod

private theorem rational_path (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (a : F) (ha : a∈good F s) (n : ℕ) (y : Fin (n+1) → PowerSeries k)
    (last : (y (Fin.last n)).constantCoeff=algebraMap F k a)
    (rel : ∀ i : Fin n, (incl k (y i.castSucc))^(2^s)+incl k (y i.castSucc)=
      Lax641446.TowerInfinity.rhs (2^s) (incl k (y i.succ))) :
    ∃ w : Fin (n+1) → F, w (Fin.last n)=a ∧ w 0∈good F s ∧ List.ofFn w ∈ tuples F s n ∧
      ∀ i, (y i).constantCoeff=algebraMap F k (w i) := by
  induction n with
  | zero =>
    refine ⟨fun _ => a,rfl,ha,Finset.mem_image.mpr ⟨a,ha,?_⟩,fun i => ?_⟩
    · simp [List.ofFn_succ]
    · have hi : i=Fin.last 0 := by apply Fin.ext; have := i.isLt; change i.val=0; omega
      rw [hi]; exact last
  | succ n ih =>
    let tail (j : Fin (n+1)) := y j.succ
    have tail_rel (i : Fin n) : (incl k (tail i.castSucc))^(2^s)+incl k (tail i.castSucc)=
        Lax641446.TowerInfinity.rhs (2^s) (incl k (tail i.succ)) := by simpa only [tail,Fin.castSucc_succ] using rel i.succ
    obtain ⟨w,wl,wg,wm,wv⟩ := ih tail last tail_rel
    have rg : (w 0)^(2^s)+w 0≠0 := (Finset.mem_filter.mp wg).2
    have kg : (tail 0).constantCoeff^(2^s)+(tail 0).constantCoeff≠0 := by
      rw [wv,←map_pow,←map_add]; exact (map_ne_zero_iff _ (algebraMap F k).injective).mpr rg
    have eq := residue_step (2^s) (by positivity) (tail 0) (y 0) kg (rel 0)
    have reduced : (y 0).constantCoeff^(2^s)+(y 0).constantCoeff=algebraMap F k (rhs F s (w 0)) := by
      change _ = algebraMap F k ((w 0)^(2^s+1)/((w 0)^(2^s)+w 0))
      simpa only [wv,map_div₀,map_add,map_pow] using eq
    obtain ⟨b,hb,hc⟩ := ground_root s positive size (w 0) wg (y 0).constantCoeff reduced
    let z : Fin (n+2) → F := Fin.cons b w
    refine ⟨z,wl,((Lax641446.TowerPoints.split F s positive size).2 _ wg).2 hb,?_,?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨List.ofFn w,wm,Finset.mem_image.mpr ⟨b,?_,?_⟩⟩
      · simpa only [List.ofFn_succ,List.headD_cons] using! hb
      · simp [z,List.ofFn_succ]
    · exact Fin.cases hc.symm (fun i => wv i)

private theorem norm_tuple {T P : Type} [Field T] [Fintype P] (x : P → T) :
    Algebra.norm T x=∏ u,x u := by
  let b := Pi.basisFun T P
  have multiplication : Algebra.leftMulMatrix b x=Matrix.diagonal x := by
    ext i j
    by_cases h : i=j
    · subst j; simp [b,Algebra.leftMulMatrix_eq_repr_mul,Pi.basisFun_apply]
    · simp [b,Algebra.leftMulMatrix_eq_repr_mul,Pi.basisFun_apply,h]
  rw [Algebra.norm_eq_matrix_det b,multiplication,Matrix.det_diagonal]

set_option maxHeartbeats 600000 in
private theorem at_ground [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s)
    (size : Fintype.card F=(2^s)^2) (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L)
    (a : Bases F s) :
    let P := Points (2^s) n
    ∃ (w : P → Fin (n+1) → F) (z : P → Fin (n+1) → PowerSeries k) (v : P → L.F →+* LaurentSeries k),
      (∀ u, w u (Fin.last n)=(a:F)) ∧ (∀ u, List.ofFn (w u)∈tuples F s n) ∧ Function.Injective w ∧
      (∀ u i, (z u i).constantCoeff=algebraMap F k (w u i) ∧ v u (L.x i)=incl k (z u i)) ∧
      (∀ u c, v u (algebraMap (RatFunc k) L.F c)=chart k (algebraMap F k a.val) c) ∧
      ∀ t, finitePoint (algebraMap F k a.val) (reciprocal k (Algebra.norm (RatFunc k) t))=∏ u,v u t := by
  let P := Points (2^s) n
  let a' := algebraMap F k a.val
  let _ := (chart k a').toAlgebra
  have ag : a.val^(2^s)+a.val≠0 := (Finset.mem_filter.mp a.property).2
  have outside : a'^(2^s)+a'≠0 := by
    dsimp only [a']; rw [←map_pow,←map_add]; exact (map_ne_zero_iff _ (algebraMap F k).injective).mpr ag
  obtain ⟨z,e,_,hz,vals,_⟩ := Lax641446.TowerGoodLattice.finite_place s positive n L liftable a' outside
  have hlast (u : P) : (z u (Fin.last n)).constantCoeff=a' := by rw [hz.1]; simp
  choose w last _ mem coord using fun u => rational_path s positive size a.val a.property n (z u) (hlast u) (hz.2.1 u)
  let v (u : P) : L.F →+* LaurentSeries k := (Pi.evalRingHom (fun _ : P => LaurentSeries k) u).comp
    (e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
  refine ⟨w,z,v,last,mem,?_,fun u i => ⟨coord u i,vals u i⟩,?_,?_⟩
  · intro u u' h
    exact hz.2.2.2 (funext fun i => (coord u i).trans ((congrArg (algebraMap F k) (congrFun h i)).trans (coord u' i).symm))
  · intro u c
    change e (1 ⊗ₜ[RatFunc k] algebraMap (RatFunc k) L.F c) u = _
    rw [←Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact congrFun (e.commutes (algebraMap (RatFunc k) (LaurentSeries k) c)) u
  · intro t
    let : Module.Finite (RatFunc k) L.F := Module.Finite.of_basis L.basis
    have global := Lax641446.TowerFiber.norm (R:=RatFunc k) (T:=LaurentSeries k) t
    exact global.symm.trans ((Algebra.norm_eq_of_algEquiv e _).symm.trans (norm_tuple _))

/--
---
conclusion: Lax641446.TowerRationalFiber.atlas
---
At a rational good base, the additive residue equation has its full
degree in distinct ground-field roots. Inductively every branch
residue therefore lies in the ground field. Distinct branches give
distinct tuples, and the known tuple count makes the enumeration
exhaustive. Multiplication in the split fiber then computes the
global norm as the product over precisely these evaluations.
-/
theorem atlas [CharP k 2] [IsAlgClosed k] (s : ℕ) (positive : 0<s) (size : Fintype.card F=(2^s)^2)
    (n : ℕ) (L : Level k (2^s) n) (liftable : AllowsEvaluation L) :
    let A := Bases F s
    let P := Points (2^s) n
    ∃ (w : A → P → Fin (n+1) → F) (z : A → P → Fin (n+1) → PowerSeries k)
      (v : A → P → L.F →+* LaurentSeries k),
      Function.Injective (fun t : A × P => List.ofFn (w t.1 t.2)) ∧
      Finset.univ.image (fun t : A × P => List.ofFn (w t.1 t.2))=Lax641446.TowerPoints.tuples F s n ∧
      (∀ a u, w a u (Fin.last n)=(a:F)) ∧
      (∀ a u i, (z a u i).constantCoeff=algebraMap F k (w a u i) ∧ v a u (L.x i)=incl k (z a u i)) ∧
      (∀ a u c, v a u (algebraMap (RatFunc k) L.F c)=chart k (algebraMap F k a.val) c) ∧
      ∀ a t, finitePoint (algebraMap F k a.val) (reciprocal k (Algebra.norm (RatFunc k) t))=∏ u, v a u t := by
  let A := Bases F s
  let P := Points (2^s) n
  choose w z v last mem separate coord base norms using at_ground s positive size n L liftable
  let visit (p : A × P) := List.ofFn (w p.1 p.2)
  have inj : Function.Injective visit := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have eq : w a i=w b j := List.ofFn_injective h
    have ab : a=b := Subtype.ext ((last a i).symm.trans ((congrFun eq (Fin.last n)).trans (last b j)))
    subst b
    rw [separate a eq]
  refine ⟨w,z,v,inj,?_,last,coord,base,norms⟩
  have inside : Finset.univ.image visit ⊆ tuples F s n := by
    intro x hx; obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx; exact mem p.1 p.2
  apply Finset.eq_of_subset_of_card_le inside
  rw [Lax641446.TowerPoints.count F s positive size n,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_prod]
  have ca : Fintype.card A=Fintype.card F-2^s := by
    change Fintype.card ↥(good F s)=_
    rw [Fintype.card_coe]; exact (Lax641446.TowerPoints.split F s positive size).1
  simp [ca,P,Points]

end
end Lax641446Proofs.TowerRationalFiber
