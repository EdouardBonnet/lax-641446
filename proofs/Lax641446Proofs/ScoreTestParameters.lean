import Lax641446.ScoreTestParameters
import Lax641446Proofs.PresentedTrials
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

theorem equal_targets {b b' n : ℕ} (D : BitSystem b) (D' : BitSystem b') (ar : Fin n → ℕ)
    (h : ∃ e : D.count=n, ∀ i, (D.test i).arity=ar (i.cast e))
    (h' : ∃ e : D'.count=n, ∀ i, (D'.test i).arity=ar (i.cast e)) :
    HEq (system D).target (system D').target := by
  have same {c : ℕ} (E : BitSystem c) (hs : ∃ e : E.count=n, ∀ i, (E.test i).arity=ar (i.cast e)) :
      sizes E=⟨n,ar⟩ := by
    obtain ⟨eq,p⟩ := hs
    subst n
    exact congrArg (fun f => (⟨E.count,f⟩ : Sizes)) (funext p)
  let T (s : Sizes) := fun i : Fin (nodes s) => target s (address.symm i)
  have rep {c : ℕ} (E : BitSystem c) : (system E).target=T (sizes E) :=
    funext fun i => target_eq E (address.symm i)
  rw [rep D,rep D']
  exact (show ∀ x y : Sizes, x=y → HEq (T x) (T y) from by rintro x _ rfl; rfl)
    _ _ ((same D h).trans (same D' h').symm)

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


open Lax641446.ScoreTestParameters Lax641446.WidthThreshold

/-- All numerical probabilities of conjunctions on a fixed primitive type list. -/
private def chances (T : Sizes) (t : ℕ) : Finset ℝ :=
  insert (honest T^t) (Finset.univ.image (fun f : Fin t → Node T.count T.arity => ∏ i, target T (f i)))

private def positiveChances (T : Sizes) (t : ℕ) := insert 1 ((chances T t).filter (0 < ·))
private def leastChance (T : Sizes) (t : ℕ) :=
  (positiveChances T t).min' (Finset.insert_nonempty _ _)

private theorem minimum (T : Sizes) (t : ℕ) :
    0<leastChance T t ∧ leastChance T t≤1 ∧ ∀ x∈chances T t, 0<x → leastChance T t≤x := by
  have mem := (positiveChances T t).min'_mem (Finset.insert_nonempty _ _)
  change leastChance T t∈insert 1 ((chances T t).filter (0 < ·)) at mem
  refine ⟨?_,Finset.min'_le _ _ (Finset.mem_insert_self ..),fun x hx pos => ?_⟩
  · rcases Finset.mem_insert.mp mem with h | h
    · rw [h]; norm_num
    · exact (Finset.mem_filter.mp h).2
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,pos⟩))

private abbrev rationals := (algebraMap ℚ ℝ).fieldRange

private theorem rationalTarget (T : Sizes) (i : Node T.count T.arity) : target T i ∈ rationals := by
  have denom (j : Fin T.count) : 1/(2:ℝ)^(T.arity j) ∈ rationals :=
    rationals.div_mem rationals.one_mem (rationals.pow_mem (natCast_mem rationals 2) _)
  have interior (m n : ℕ) : (m:ℝ)/(n:ℝ) ∈ rationals :=
    rationals.div_mem (natCast_mem rationals m) (natCast_mem rationals n)
  have seven : (7:ℝ)/8 ∈ rationals := by simpa using interior 7 8
  have three : (3:ℝ)/4 ∈ rationals := by simpa using interior 3 4
  rcases i with name | ⟨pair,side⟩
  · cases name with
    | zero => exact rationals.zero_mem
    | one => exact rationals.one_mem
    | literal _ => simp [target,nameTarget]
    | tuple _ sg => cases sg <;> simp [target,nameTarget,seven]
    | triple sg => cases sg <;> simp [target,nameTarget,three]
    | ordinary j => exact denom j
  · cases pair with
    | tuple a sg i => cases sg <;> cases side <;> simp [target,pairTarget,seven]
    | triple sg i => cases sg <;> cases side <;> simp [target,pairTarget,three]
    | ordinary j =>
      cases side with
      | false => exact denom j.1
      | true => simp [target,pairTarget]

private theorem honestRat (T : Sizes) : honest T ∈ rationals :=
  rationals.sum_mem fun _ _ => rationals.mul_mem (rationals.div_mem rationals.one_mem (natCast_mem rationals _)) (rationalTarget T _)

private theorem chanceRat (T : Sizes) (t : ℕ) (x : ℝ) (mem : x∈chances T t) : x ∈ rationals := by
  rcases Finset.mem_insert.mp mem with eq | mem
  · rw [eq]; exact rationals.pow_mem (honestRat T) _
  · obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp mem
    exact rationals.prod_mem fun _ _ => rationalTarget T _

private theorem leastRat (T : Sizes) (t : ℕ) : leastChance T t ∈ rationals := by
  have mem := (positiveChances T t).min'_mem (Finset.insert_nonempty _ _)
  change leastChance T t∈insert 1 ((chances T t).filter (0 < ·)) at mem
  rcases Finset.mem_insert.mp mem with eq | mem
  · rw [eq]; exact rationals.one_mem
  · exact chanceRat _ _ _ (Finset.mem_filter.mp mem).1

private theorem actualChance {b : ℕ} (D : BitSystem b) (R : Realization D) (M : Tests b) (hs : M.system=system D)
    (v : Vertical M) : Lax641446.WidthThreshold.target M v ∈ chances (sizes D) (M.context+1) := by
  obtain ⟨sys,c,l,u,bd,err,tol,hl,hu,he,hp⟩ := M
  dsimp only at hs
  subst sys
  cases v with
  | none =>
    unfold chances
    apply Finset.mem_insert.mpr
    exact Or.inl (congrArg (·^(c+1)) (honest_eq D R))
  | some s =>
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨fun i => address.symm (s i),Finset.mem_univ _,Finset.prod_congr rfl ?_⟩
    exact fun i _ => (target_eq D _).symm

private def menuSize (T : Sizes) (t : ℕ) :=
  (nodes T^t+1)+2*(Fintype.card (Arrow T.count T.arity)*nodes T^(t-1))+2

private theorem actualModes {b : ℕ} (D : BitSystem b) (M : Tests b) (hs : M.system=system D) :
    Lax641446.ScorePathMenu.modes M=menuSize (sizes D) (M.context+1) := by
  have types : M.system.types=nodes (sizes D) := by rw [hs]; rfl
  have orders : M.system.orders=Fintype.card (Arrow (sizes D).count (sizes D).arity) := by rw [hs]; rfl
  simp only [Lax641446.ScorePathMenu.modes,Vertical,Ordered,Fintype.card_option,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    types,orders,menuSize,Nat.add_sub_cancel]

open Lax641446.GapReduction Lax641446.QuadraticLines in
theorem preserving (mix lower upper bound : ℝ) (hl : 0<lower) (hu : 0≤upper)
    {μ B : ℝ} {k power : ℕ} (hmix : μ≤mix) (P : Formula → {b : ℕ} → BitSystem b → Prop)
    (all : ∀ F : Formula, ∃ (b : ℕ) (D : BitSystem b), P F D ∧ Lax641446.FiniteSeedLaws.Input D ∧
      b≤(2*(3*formulaSize F+1))^power ∧ D.mixing=μ ∧ D.B=B ∧ D.extras=k ∧
      (∀ j, (D.ordinary j).arity=22) ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D Lax641446.FormulaTests.tolerance)) :
    ∃ C : Common, ∀ F, ∃ E : Presentation C mix lower upper bound F,
      P F E.D ∧
      let m := Fintype.card E.D.questions.Kˣ
      C.queries=C.length*max 8 (max ((m+1)*m) (22*m)) := by
  obtain ⟨_,D₀,_,_,_,_,hB₀,hk₀,ord₀,_,_⟩ := all []
  let T := sizes D₀
  let m := Fintype.card D₀.questions.Kˣ
  let arity := max 8 (max ((m+1)*m) (22*m))
  obtain ⟨t,ζ,ε,ht,hζ,small,hε,choose⟩ := Lax641446.ScoreTestParameters.uniform D₀ ord₀ lower upper bound
    Lax641446.FormulaTests.tolerance hl hu (by norm_num [Lax641446.FormulaTests.tolerance])
  obtain ⟨R₀⟩ := Lax641446.PrimitiveFamily.build D₀
  have hp : 0<honest T := (honest_eq D₀ R₀) ▸ R₀.honest_pos
  have hp1 : honest T≤1 := (honest_eq D₀ R₀) ▸ R₀.honest_lt.le
  obtain ⟨lp,l1,use_least⟩ := minimum T t
  let C : Common := ⟨power,t*arity,t,menuSize T t,honest T^t,leastChance T t,ζ,ε,ht,by unfold menuSize; omega,
    pow_pos hp _,pow_le_one₀ hp.le hp1,RingHom.mem_fieldRange.mp (rationals.pow_mem (honestRat T) t),lp,l1,RingHom.mem_fieldRange.mp (leastRat T t),hζ,small,hε⟩
  refine ⟨C,fun F => ?_⟩
  obtain ⟨b,D,prop,raw,count,hμ,hB,hk,ord,yes,no⟩ := all F
  have sameM : Fintype.card D.questions.Kˣ=m := by exact_mod_cast hB.trans hB₀.symm
  have ex := hk.trans hk₀.symm
  have shape : sizes D=T := (fixed_sizes D ord).trans (by rw [ex,sameM]; exact (fixed_sizes D₀ ord₀).symm)
  obtain ⟨M,hs,ctx,lo,up,bd,tol,err,param,slack⟩ := choose D ex (hB.trans hB₀.symm) ord
  have fits : ∀ j, (D.test j).arity≤arity := by
    have all : ∀ i, (sizes D).arity i≤arity := by
      rw [fixed_sizes D ord,sameM]
      intro i
      apply le_trans _ (le_max_right 8 _)
      exact Fin.cases (le_max_left _ _) (fun _ => le_max_right _ _) i
    exact all
  have sampler := Lax641446.PresentedTrials.uniform_sampler M D raw hs (le_max_left _ _) fits
  rw [ctx] at sampler
  obtain ⟨P,⟨seeds⟩⟩ := sampler
  obtain ⟨R⟩ := Lax641446.PrimitiveFamily.build D
  refine ⟨⟨b,D,M,P,seeds,raw,count,hμ.le.trans hmix,hs,ctx,?_,?_,?_,?_,lo,up,bd,tol,err,param,slack,yes,no⟩,prop,?_⟩
  · change Lax641446.ScorePathMenu.modes M=menuSize T t
    rw [actualModes D M hs,shape,ctx]
  · change M.system.honest^(M.context+1)=honest T^t
    rw [hs,honest_eq D R,shape,ctx]
  · intro v pos
    apply use_least _ _ pos
    simpa only [←shape,←ctx] using actualChance D R M hs v
  · exact fun v => RingHom.mem_fieldRange.mp (chanceRat _ _ _ (actualChance D R M hs v))
  · change C.queries=C.length*max 8 (max ((Fintype.card D.questions.Kˣ+1)*_) (22*_))
    rw [sameM]

/--
---
conclusion: Lax641446.ScoreTestParameters.presentations
---
All formulas use the same primitive arities, so their indexed type targets
and prescribed vertical probabilities are the same finite list. Take the
smallest positive entry together with one. Count all menu modes and use the
maximum primitive arity to realize each primary and endpoint predicate by
a program of the same fixed length across the entire formula family.
-/
theorem presentations (mix lower upper bound : ℝ) (hm : 0<mix) (hl : 0<lower) (hu : 0≤upper) :
    ∃ C : Common, ∀ F, Nonempty (Presentation C mix lower upper bound F) := by
  obtain ⟨μ,B,k,power,_,hmix,all⟩ := Lax641446.TowerTestFamily.sampled_family mix hm
  obtain ⟨C,h⟩ := preserving mix lower upper bound hl hu (B:=B) (k:=k) (power:=power) hmix
    (fun _ {_} _ => True) (fun F => by
      obtain ⟨b,D,h⟩ := all F
      exact ⟨b,D,trivial,h⟩)
  exact ⟨C,fun F => ⟨(h F).choose⟩⟩

end
end Lax641446Proofs.ScoreTestParameters
