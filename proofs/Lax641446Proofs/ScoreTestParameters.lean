import Lax641446.ScoreTestParameters
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreTestParameters
open Lax641446.PrimitiveFamily Lax641446.ExteriorSelection Lax641446.RareConjunction Lax641446.FieldQuestions
open scoped Classical
noncomputable section

private abbrev Sizes := (n : ℕ) × (Fin n → ℕ)

private abbrev Sizes.count (T : Sizes) := T.1
private abbrev Sizes.arity (T : Sizes) := T.2

private def sizes {b : ℕ} (D : BitSystem b) : Sizes := ⟨D.count,fun j => (D.test j).arity⟩
private def prescribed (k m : ℕ) : Sizes := ⟨k+1, Fin.cases ((m+1)*m) (fun _ => 22*m)⟩

private theorem fixed_sizes {b : ℕ} (D : BitSystem b) (ordinary : ∀ j, (D.ordinary j).arity=22) :
    sizes D=prescribed D.extras (Fintype.card D.questions.Kˣ) := by
  apply congrArg (fun f : Fin D.count → ℕ => (⟨D.count,f⟩ : Sizes))
  funext i
  have card : Fintype.card D.questions.K=Fintype.card D.questions.Kˣ+1 := by
    rw [Fintype.card_units]; have := Fintype.card_pos (α:=D.questions.K); omega
  refine Fin.cases ?_ (fun j => ?_) i
  · change Fintype.card (Fin (Fintype.card D.questions.K) × D.questions.Kˣ)=(Fintype.card D.questions.Kˣ+1)*_
    rw [←Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,←card]
  · change Fintype.card (Fin (D.ordinary j).arity × D.questions.Kˣ)=22*_
    rw [←Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,ordinary]

private def nameTarget (T : Sizes) : Name T.count → ℝ
  | .zero => 0
  | .one => 1
  | .literal _ => 1/2
  | .tuple _ s => if s then 1/8 else 7/8
  | .triple s => if s then 1/4 else 3/4
  | .ordinary j => 1/(2:ℝ)^(T.arity j)

private def pairTarget (T : Sizes) : Order T.count T.arity → Bool → ℝ
  | .tuple _ s _, side => if side=s then 1/2 else if s then 1/8 else 7/8
  | .triple s _, side => if side=s then 1/2 else if s then 1/4 else 3/4
  | .ordinary ⟨j,_⟩, side => if side then 1/2 else 1/(2:ℝ)^(T.arity j)

private def target (T : Sizes) : Node T.count T.arity → ℝ
  | .inl i => nameTarget T i
  | .inr (j,s) => pairTarget T j s

private def nodes (T : Sizes) := Fintype.card (Node T.count T.arity)
private def weight (T : Sizes) (_ : Fin (nodes T)) : ℝ := 1/(nodes T:ℝ)
private def honest (T : Sizes) : ℝ := ∑ i, weight T i * target T (address.symm i)
private def endpoint (T : Sizes) (v : Bool) (x : Fin (Fintype.card (Arrow T.count T.arity))) : Fin (nodes T) :=
  address (side v (arrow.symm x))

private theorem target_eq {b : ℕ} (D : BitSystem b) (u : Node D.count (fun j => (D.test j).arity)) :
    (chooseType (typeOf D) (orderOf D) u).target=target (sizes D) u := by
  cases u with
  | inl n =>
    cases n with
    | literal p => cases p <;> rfl
    | tuple p s => cases p <;> rfl
    | _ => rfl
  | inr t =>
    obtain ⟨j,s⟩ := t
    cases j with
    | tuple paired sg i => cases paired <;> rfl
    | triple sg i => rfl
    | ordinary q => obtain ⟨j,i⟩ := q; rfl

private theorem honest_eq {b : ℕ} (D : BitSystem b) (R : Realization D) :
    (system D).honest=honest (sizes D) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [R.uniform]
  exact congrArg (fun x => 1/((system D).types:ℝ)*x) (target_eq D (address.symm i))

private def numerical (T : Sizes) (lower upper bound : ℝ) (t : ℕ) :=
  envelope (weight T) (endpoint T false) (endpoint T true) (honest T)
    (1/(nodes T:ℝ)) lower upper bound t

private theorem numerical_eq {b : ℕ} (D : BitSystem b) (R : Realization D) (l u B : ℝ) (t : ℕ) :
    envelope (system D).mix.weight (system D).left (system D).right (system D).honest
      ((system D).mix.weight R.anchor.top) l u B t=numerical (sizes D) l u B t := by
  have w : (system D).mix.weight=weight (sizes D) := funext (fun i => R.uniform i)
  rw [w,honest_eq D R]
  rfl

/--
---
conclusion: Lax641446.ScoreTestParameters.uniform
---
The line test queries the whole field, and each ordinary test queries
22 points. The binary test reads every mask at each such point. This
fixes the list of types, target probabilities, and comparison endpoints.
Choose the decoding tolerance using the largest arity, then use the
rare-event estimate once for this common numerical list.
-/
theorem uniform {b₀ : ℕ} (D₀ : BitSystem b₀) (ordinary : ∀ j, (D₀.ordinary j).arity=22)
    (lower upper bound η : ℝ) (hl : 0<lower) (hu : 0≤upper) (he : 0<η) :
    ∃ (t : ℕ) (ζ ε : ℝ), 4≤t ∧ 0<ζ ∧ ζ≤1/10^8 ∧ 0<ε ∧ ∀ {b : ℕ} (D : BitSystem b),
      D.extras=D₀.extras → D.B=D₀.B → (∀ j, (D.ordinary j).arity=22) →
      ∃ M : Tests b, M.system=system D ∧ M.context+1=t ∧ M.lower=lower ∧ M.upper=upper ∧
        M.bound=bound ∧ M.tolerance=ζ ∧ M.error=ε ∧ Nonempty (Parameters M) ∧
        ∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*ζ<η := by
  let T := sizes D₀
  let m := Fintype.card D₀.questions.Kˣ
  let A := max ((m+1)*m) (22*m)
  let C := (2:ℝ)^A*(1+(A:ℝ)+416*A*m)
  let ζ := min (1/10^8) (η/(C+1))
  have hc : 0<C := by dsimp [C]; positivity
  have zp : 0<ζ := lt_min (by norm_num) (div_pos he (by linarith))
  obtain ⟨R₀⟩ := Lax641446.PrimitiveFamily.build D₀
  have hp : 0<honest T := (honest_eq D₀ R₀) ▸ R₀.honest_pos
  have hp1 : honest T<1 := (honest_eq D₀ R₀) ▸ R₀.honest_lt
  obtain ⟨t,ht,use⟩ := Lax641446.RareConjunction.uniform (weight T) (endpoint T false) (endpoint T true)
    (honest T) (1/(nodes T:ℝ)) lower upper bound ζ hp hp1 hl zp
  obtain ⟨ep,env⟩ := use t le_rfl
  let ε := epsilon (honest T) lower t
  refine ⟨t,ζ,ε,ht,zp,min_le_left _ _,ep,?_⟩
  intro b D ex masks ord
  obtain ⟨R⟩ := Lax641446.PrimitiveFamily.build D
  have sameM : Fintype.card D.questions.Kˣ=m := by exact_mod_cast masks
  have shape : sizes D=T := (fixed_sizes D ord).trans (by rw [ex,sameM]; exact (fixed_sizes D₀ ordinary).symm)
  have sameP := (honest_eq D R).trans (congrArg honest shape)
  let M : Tests b := ⟨system D,t-1,lower,upper,bound,ε,ζ,hl,hu,ep,R.honest_pos⟩
  have count : M.context+1=t := by change t-1+1=t; omega
  refine ⟨M,rfl,count,rfl,rfl,rfl,rfl,rfl,⟨⟨R.anchor,R.honest_lt,count.symm ▸ ht,?_,?_⟩⟩,?_⟩
  · rw [count]; change ε≤epsilon (system D).honest lower t; rw [sameP]
  · rw [count]; change envelope _ _ _ _ _ lower upper bound t<ζ
    rw [numerical_eq D R,shape]; exact env
  · intro j
    have ar : (D.test j).arity≤A := by
      have all : ∀ i, (sizes D).arity i≤A := by
        rw [fixed_sizes D ord,sameM]
        intro i
        exact Fin.cases (le_max_left _ _) (fun _ => le_max_right _ _) i
      exact all j
    have leR : ((D.test j).arity:ℝ)≤A := by exact_mod_cast ar
    have hB : D.B=(m:ℝ) := masks
    rw [hB]
    have coeff : (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*m)≤C := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) ar) _ (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right leR (Nat.cast_nonneg m : (0:ℝ)≤m)]
    have ratio : ζ*(C+1)≤η := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right coeff zp.le).trans_lt (by nlinarith)

/--
---
conclusion: Lax641446.ScoreTestParameters.formulas
---
Choose the numerical list using the empty formula as reference. All
formulas over the common field have the same arities and mask count.
The same repetition parameters apply to their actual predicate laws.
-/
theorem formulas (mix lower upper bound : ℝ) (hm : 0<mix) (hl : 0<lower) (hu : 0≤upper) :
    ∃ (power t : ℕ) (ζ ε : ℝ), 4≤t ∧ 0<ζ ∧ ζ≤1/10^8 ∧ 0<ε ∧ ∀ F : Lax641446.GapReduction.Formula,
      ∃ (b : ℕ) (D : BitSystem b) (M : Tests b),
        b≤(2*(3*Lax641446.GapReduction.formulaSize F+1))^power ∧ D.mixing≤mix ∧
        M.system=system D ∧ M.context+1=t ∧ M.lower=lower ∧ M.upper=upper ∧ M.bound=bound ∧
        M.tolerance=ζ ∧ M.error=ε ∧ Nonempty (Parameters M) ∧
        (∀ j, (2:ℝ)^(D.test j).arity*(1+(D.test j).arity+416*(D.test j).arity*D.B)*ζ<Lax641446.FormulaTests.tolerance) ∧
        (Lax641446.GapReduction.Satisfiable F → ∃ f : D.questions.space → D.questions.K,
          (∀ x h, 0<D.questions.directions.weight h → Lax641446.QuadraticLines.Line f x h) ∧
          ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
        (¬Lax641446.GapReduction.Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance) := by
  obtain ⟨μ,B,k,power,_,hmix,all⟩ := Lax641446.TowerTestFamily.family mix hm
  obtain ⟨_,D₀,_,_,hB₀,hk₀,ord₀,_,_⟩ := all []
  obtain ⟨t,ζ,ε,ht,hζ,small,hε,choose⟩ := Lax641446.ScoreTestParameters.uniform D₀ ord₀ lower upper bound
    Lax641446.FormulaTests.tolerance hl hu (by norm_num [Lax641446.FormulaTests.tolerance])
  refine ⟨power,t,ζ,ε,ht,hζ,small,hε,fun F => ?_⟩
  obtain ⟨b,D,count,hμ,hB,hk,ord,yes,no⟩ := all F
  obtain ⟨M,hs,ctx,lo,up,bd,tol,err,param,slack⟩ := choose D (hk.trans hk₀.symm) (hB.trans hB₀.symm) ord
  exact ⟨b,D,M,count,hμ.le.trans hmix,hs,ctx,lo,up,bd,tol,err,param,slack,yes,no⟩

end
end Lax641446Proofs.ScoreTestParameters
