import Lax641446.TagFields
import Lax641446Proofs.OraclePacking
import Mathlib.Tactic

namespace Lax641446Proofs.TagFields
open Lax641446.OraclePacking Lax641446.MinorSlack Lax641446.TagFields Lax641446.RankMinors Matrix
open scoped Classical BigOperators
noncomputable section
variable {I K : Type} [Field K]

private def address (M : Minor I) : Factor (Index I) where
  indices := Fin M.size
  row i := .inl (M.row i)
  col j := .inl (M.col j)

private def tagged (M : Minor I) (r : Bool) (i j : I) :=
  (address M).append (.inr (r,i)) (.inr (r,j))

private lemma readBank (A : Space I K) (b : Bool) (U : Mat I K) : base (A+bank b U)=base A := by
  ext i j; change A (.inl i) (.inl j)+0=A _ _; exact add_zero _

private lemma active (M : Minor I) (r b : Bool) (i j : I) (U : Mat I K) (A : Space I K) :
    delta (tagged M r i j).eval b U A = (if b=r then U i j else 0)*M.eval (base A) := by
  unfold delta tagged
  rw [Lax641446Proofs.OraclePacking.borderEval,Lax641446Proofs.OraclePacking.borderEval]
  simp only [address,Matrix.add_apply,bank,add_zero,and_self]
  exact Lax641446.RankMinors.corner _ _ _ _ _

private lemma unchanged (M : Minor I) (b : Bool) (U : Mat I K) (A : Space I K) :
    (address M).eval (A+bank b U) = M.eval (base A) :=
  congrArg M.eval (readBank A b U)

private lemma inactive (M : Minor I) {r b : Bool} (ne : b≠r) (i j : I) (U : Mat I K) (A : Space I K) :
    (tagged M r i j).eval (A+bank b U) = (tagged M r i j).eval A := by
  have h := active M r b i j U A
  rw [if_neg ne,zero_mul] at h
  exact sub_eq_zero.mp h

private def coord (i j : I) : Mat I K →ₗ[K] K where
  toFun U := U i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prod (P Q : Factor (Index I)) (A : Space I K) := P.eval A*Q.eval A

private lemma prod_mem (P Q : Factor (Index I)) : prod P Q ∈ products (Index I) K :=
  Submodule.subset_span ⟨P,Q,rfl⟩

private lemma prodDelta {b : Bool} (M : Minor I) (i j : I) (g : Space I K → K)
    (hg : ∀ A U, g (A+bank b U)=g A) (A : Space I K) (U : Mat I K) :
    delta (fun X => (tagged M b i j).eval X*g X) b U A = U i j*(M.eval (base A)*g A) := by
  change (tagged M b i j).eval (A+bank b U)*g (A+bank b U)-(tagged M b i j).eval A*g A=_
  rw [hg,←sub_mul,←delta,active,if_pos rfl]; ring

private lemma prodAffine {b : Bool} (M : Minor I) (i j : I) (g : Space I K → K)
    (hg : ∀ A U, g (A+bank b U)=g A) : Affine b (fun A => (tagged M b i j).eval A*g A) := by
  intro A
  refine ⟨(M.eval (base A)*g A) • coord i j,fun U => ?_⟩
  rw [prodDelta M i j g hg]; change _ = _ * U i j; ring

private lemma affineZero (b : Bool) : Affine b (0 : Space I K → K) :=
  fun _ => ⟨0,by intro U; change 0-0=0; ring⟩

private lemma affineAdd {b : Bool} {f g : Space I K → K} (hf : Affine b f) (hg : Affine b g) :
    Affine b (f+g) := by
  intro A; obtain ⟨l,hl⟩ := hf A; obtain ⟨m,hm⟩ := hg A
  refine ⟨l+m,fun U => ?_⟩
  simp only [LinearMap.add_apply,←hl,←hm,delta,Pi.add_apply]; ring

private lemma affineSmul {b : Bool} (c : K) {f : Space I K → K} (hf : Affine b f) :
    Affine b (c • f) := by
  intro A; obtain ⟨l,hl⟩ := hf A
  refine ⟨c • l,fun U => ?_⟩
  simp only [LinearMap.smul_apply,←hl,delta,Pi.smul_apply,smul_eq_mul]; ring

private lemma diff_zero (b : Bool) (U : Mat I K) (A : Space I K) : delta 0 b U A = 0 := sub_self _
private lemma diffZeroFun (b : Bool) (U : Mat I K) : delta 0 b U = 0 := funext (diff_zero b U)
private lemma diffAdd {b : Bool} {U : Mat I K} (f g : Space I K → K) :
    delta (f+g) b U = delta f b U + delta g b U := by
  funext A; simp only [delta,Pi.add_apply]; ring
private lemma diffSmul {b : Bool} {U : Mat I K} (c : K) (f : Space I K → K) :
    delta (c • f) b U = c • delta f b U := by
  funext A; simp only [delta,Pi.smul_apply,smul_eq_mul]; ring

/--
---
conclusion: Lax641446.TagFields.realize
---
For each residual, append an address entry in the first bank to the first
minor. For a mixed residual also append an entry in the second bank to
the other minor. A bank shift changes only its designated corner. The
other factor stays fixed, giving a linear bank increment. Sum over the
span representation of the residual.
-/
theorem realize (f : Mat I K → K) (h : f ∈ residual I K) :
    ∃ l m n : Space I K → K,
      l∈products (Index I) K ∧ m∈products (Index I) K ∧ n∈products (Index I) K ∧
      Affine false l ∧ Affine false m ∧ Affine true m ∧ Affine false n ∧ identity f l m n := by
  have z := (products (Index I) K).zero_mem
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,M,N,rfl⟩ := hf
    have same (b : Bool) (A : Space I K) (U : Mat I K) : (address N).eval (A+bank b U) = (address N).eval A := unchanged N b U A
    cases g with
    | off i j ne =>
      refine ⟨_,0,0,prod_mem (tagged M false i j) (address N),z,z,
        prodAffine M i j _ (same false),affineZero _,affineZero _,affineZero _,?_⟩
      intro A; dsimp only
      simp only [diffZeroFun,Pi.zero_apply,add_zero]
      refine Eq.trans ?_ (prodDelta M i j _ (same false) A (off (base A))).symm
      change (base A i j)*M.eval (base A)*N.eval (base A) = (off (base A) i j)*(M.eval (base A)*N.eval (base A))
      simp [off,ne,mul_assoc]
    | boolean i =>
      refine ⟨0,0,_,z,z,prod_mem (tagged M false i i) (address N),
        affineZero _,affineZero _,affineZero _,prodAffine M i i _ (same false),?_⟩
      intro A; dsimp only
      simp only [diffZeroFun,Pi.zero_apply,zero_add]
      refine Eq.trans ?_ (prodDelta M i i _ (same false) A (diagonalBool (base A))).symm
      change _ = diagonalBool (base A) i i*(M.eval (base A)*N.eval (base A))
      simp [Form.eval,diagonalBool,mul_assoc]
    | offDiag i j ne =>
      let P := tagged M false i j
      let Q := tagged N true i i
      have pStable (A : Space I K) (U : Mat I K) : P.eval (A+bank true U)=P.eval A := inactive M (by decide) i j U A
      have qStable (A : Space I K) (U : Mat I K) : Q.eval (A+bank false U)=Q.eval A := inactive N (by decide) i i U A
      have swap : prod P Q = (fun A : Space I K => Q.eval A*P.eval A) := funext fun _ => mul_comm ..
      refine ⟨0,prod P Q,0,z,prod_mem P Q,z,affineZero _,prodAffine M i j _ qStable,
        swap ▸ prodAffine N i i _ pStable,affineZero _,?_⟩
      intro A; dsimp only
      simp only [diffZeroFun,Pi.zero_apply,zero_add,add_zero]
      let T := base A
      let V := off T
      let W := diagonalMinus T
      change _ = delta (delta (prod P Q) true W) false V A
      rw [swap]; unfold delta
      have first (B : Space I K) : (Q.eval (B+bank true W)*P.eval (B+bank true W) - Q.eval B*P.eval B) =
          W i i*(N.eval (base B)*P.eval B) := prodDelta N i i _ pStable B W
      rw [first,first,readBank]
      have inc : P.eval (A+bank false V)-P.eval A=V i j*M.eval T := (active M false false i j V A).trans (by simp [T])
      change (T i j*(T i i-1))*M.eval T*N.eval T = W i i*(N.eval T*P.eval (A+bank false V))-W i i*(N.eval T*P.eval A)
      have vo : V i j=T i j := if_neg ne
      have wo : W i i=T i i-1 := if_pos rfl
      rw [vo] at inc
      rw [wo]
      linear_combination -(T i i-1)*N.eval T*inc
  | zero => exact ⟨0,0,0,z,z,z,affineZero _,affineZero _,affineZero _,affineZero _,by
      intro A; simp only [diffZeroFun,Pi.zero_apply,zero_add]⟩
  | add f g _ _ ih jh =>
    obtain ⟨a,b,c,ha,hb,hc,aa,ab,bb,ac,eq⟩ := ih
    obtain ⟨d,e,k,hd,he,hk,ad,ae,be,ak,eq'⟩ := jh
    refine ⟨a+d,b+e,c+k,Submodule.add_mem _ ha hd,Submodule.add_mem _ hb he,Submodule.add_mem _ hc hk,
      affineAdd aa ad,affineAdd ab ae,affineAdd bb be,affineAdd ac ak,fun A => ?_⟩
    simp only [Pi.add_apply,eq A,eq' A,diffAdd]; ring
  | smul s f _ ih =>
    obtain ⟨a,b,c,ha,hb,hc,aa,ab,bb,ac,eq⟩ := ih
    refine ⟨s • a,s • b,s • c,Submodule.smul_mem _ s ha,Submodule.smul_mem _ s hb,Submodule.smul_mem _ s hc,
      affineSmul _ aa,affineSmul _ ab,affineSmul _ bb,affineSmul _ ac,fun A => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,eq A,diffSmul]; ring

end
end Lax641446Proofs.TagFields
