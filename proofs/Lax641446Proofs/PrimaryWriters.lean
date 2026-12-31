import Lax641446.PrimaryWriters
import Lax641446Proofs.SamplerSums
import Lax641446Proofs.PrimitivePrograms

namespace Lax641446Proofs.PrimaryWriters
open Lax641446.GapReduction Lax641446.ScoreCells Lax641446.PrimitivePrograms Lax641446.ScoreKeys
open Lax641446.DemandWriters Lax641446.PrefixLaws Lax641446.ExteriorSelection Lax641446.DemandTemplate
open Lax641446.FourCalibration Lax641446.PrimaryWriters Lax641446.EntropyRounding
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.KeyWriters Lax641446Proofs.SeedTables
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws Lax641446Proofs.SamplerSums
open Lax641446.TableWriters Lax641446.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {t k b d : ℕ}

private def select (n : Fin t → ℕ) (f : Fin t → ℕ → ℕ) (s : ℕ) :=
  let N := ∏ i, n i
  ∑ i, if s / N = i.val then f i (s % N / (∏ j : Fin i.val, n (j.castLE i.isLt.le)) % n i) else 0

private theorem select_eq (n : Fin t → ℕ) (f : Fin t → ℕ → ℕ) (s : Fin (t * ∏ i, n i)) :
    select n f s = let p := finProdFinEquiv.symm s
                   f p.1 (finPiFinEquiv.symm p.2 p.1) := by
  let p : Fin t × Fin (∏ i, n i) := finProdFinEquiv.symm s
  change (∑ i : Fin t, if p.1.val = i.val then f i (p.2.val / (∏ j : Fin i.val, n (j.castLE i.isLt.le)) % n i) else 0) = _
  simp only [Fin.val_inj,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rfl

private theorem select_fp (D : Fin t → Draws k) (f : Fin t → BitString → ℕ → ℕ)
    (read : ∀ i, Polytime oneIndex unary (fun p => f i p.1 p.2)) :
    Polytime oneIndex unary (fun p => select (fun i => (D i).count p.1) (fun i => f i p.1) p.2) := by
  apply indexed_one
  intro x s hx hs
  have count (i) := (unary_of_machine (D i).count_time).comp hx
  have total := finite_prod Finset.univ _ count
  dsimp only [select]
  apply finite_sum
  intro i
  have place := finite_prod Finset.univ _ (fun j : Fin i.val => count (j.castLE i.isLt.le))
  exact UnaryFn.ite (FPPred.eq (hs.div total) (UnaryFn.const i.val))
    (call1 (read i) hx (((hs.mod total).div place).mod (count i))) (UnaryFn.const 0)

/--
---
conclusion: Lax641446.PrimaryWriters.mixed
---
Use the quotient to select a type. The remainder encodes all the
independent seeds in mixed radix. Read the selected program using
division by the product of the preceding sizes and reduction modulo
its own size. The number of types is fixed.
-/
theorem mixed (ht : 0<t) (D : Fin t → Draws k) :
    ∃ M : Draws k, ∀ {b : ℕ} {sizes : Fin t → ℕ} (draw : ∀ i, Fin (sizes i) → Program b k) (x : BitString),
      (∀ i, Reads (D i) x (draw i)) → Reads M x (pick draw) := by
  let zero : Fin t := ⟨0,ht⟩
  let count (x : BitString) (i : Fin t) := (D i).count x
  let M : Draws k := {
    bits := (D zero).bits
    count := fun x => t * ∏ i, count x i
    query := fun x s r => select (count x) (fun i j => (D i).query x j r) s
    test := fun x => select (count x) (fun i => (D i).test x)
    bits_time := (D zero).bits_time
    count_time := machine_of_unary ((UnaryFn.const t).mul
      (finite_prod _ _ fun i => unary_of_machine (D i).count_time))
    query_time := fun r => select_fp D (fun i x j => (D i).query x j r) (fun i => (D i).query_time r)
    test_time := select_fp D (fun i => (D i).test) (fun i => (D i).test_time) }
  refine ⟨M,?_⟩
  intro b sizes draw x h
  have hc : count x = sizes := funext fun i => (h i).count
  refine ⟨(h zero).bits,?_,?_,?_⟩
  · change t * (∏ i, count x i) = _
    rw [hc]
  · intro s r
    change select (count x) (fun i j => (D i).query x j r) s = _
    rw [hc,select_eq]
    exact (h _).query _ _
  · intro s
    change select (count x) (fun i => (D i).test x) s = _
    rw [hc,select_eq]
    exact (h _).test _

private theorem marginal {n : Fin t → ℕ} (pos : ∀ i, 0<n i) (i : Fin t) (f : Fin (n i) → ℝ) :
    (∑ s : Fin (∏ j, n j), (1 / (↑(∏ j, n j):ℝ))*f (finPiFinEquiv.symm s i)) =
    ∑ j, (1 / (n i:ℝ))*f j := by
  let Y := (j : {j // j ≠ i}) → Fin (n j.val)
  let e : Fin (∏ j, n j) ≃ Fin (n i) × Y :=
    finPiFinEquiv.symm.trans (Equiv.piSplitAt i (fun j => Fin (n j)))
  have card : ∏ j, n j = n i * Fintype.card Y := by
    simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_congr e
  have : Nonempty Y := ⟨fun j => ⟨0,pos _⟩⟩
  have nz : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  refine (e.sum_comp (fun s => (1 / (↑(∏ j, n j):ℝ))*f s.1)).trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card,Nat.cast_mul]
  field_simp

/--
---
conclusion: Lax641446.PrimaryWriters.mixture_law
---
Splitting the tuple of draws at the selected position identifies its
fiber with the product of all other seed spaces. Their cardinality
cancels from the uniform average. Averaging over types now gives the
prescribed mixture law.
-/
theorem mixture_law (S : Primitive b) (ht : 0<S.types)
    (uniformTypes : S.mix = uniform (Fin S.types) ⟨⟨0,ht⟩⟩)
    {sizes : Fin S.types → ℕ} (hd : ∀ i, 0<sizes i)
    (draw : ∀ i, Fin (sizes i) → Program b k) (laws : ∀ i, predicateLaw (hd i) (draw i) = S.law i) :
    predicateLaw (Nat.mul_pos ht (Finset.prod_pos fun i _ => hd i)) (pick draw) = mixture S := by
  apply law_eq
  intro f
  let N := ∏ i, sizes i
  have mix : mean (mixture S) f = ∑ i, (1/(S.types:ℝ))*mean (predicateLaw (hd i) (draw i)) f := by
    simp only [laws,mean,mixture,Primitive.mixture,uniformTypes,uniform,Fintype.card_fin,
      Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [mix,predicateLaw,mean_map]
  let term (p : Fin S.types × Fin N) := (1/(↑(S.types*N):ℝ)) *
    f (draw p.1 (finPiFinEquiv.symm p.2 p.1)).eval
  change (∑ s : Fin (S.types*N), (1/(Fintype.card (Fin (S.types*N)):ℝ))*f (pick draw s).eval) = _
  rw [Fintype.card_fin]
  refine (finProdFinEquiv.symm.sum_comp term).trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [predicateLaw,mean_map,mean]
  simp only [uniform,Fintype.card_fin]
  rw [←marginal hd i (fun j => f (draw i j).eval),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  dsimp only [term,N]
  rw [Nat.cast_mul,←mul_assoc,one_div,one_div,one_div,mul_inv]

private def conjunctionTable (k n : ℕ) (p : Pattern k n) (v : Cube (n*k)) :=
  decide (∀ i, p i (fun j => v (finProdFinEquiv (i,j))) = true)

private def conjunctionCode (k n : ℕ) (f : Fin n → ℕ) :=
  ∑ p : Pattern k n, if ∀ i, f i = code (p i) then code (conjunctionTable k n p) else 0

private theorem conjunction_eq {n : ℕ} (p : Pattern k n) :
    conjunctionCode k n (fun i => code (p i)) = code (conjunctionTable k n p) := by
  have eq (r : Pattern k n) : (∀ i, code (p i) = code (r i)) ↔ p=r := by
    simp [code,Fin.val_inj,funext_iff]
  simp only [conjunctionCode,eq,Finset.sum_ite_eq,Finset.mem_univ,if_true]

private def slot (D : Draws k) (x : BitString) (s i : ℕ) := s/(D.count x)^i % D.count x

private theorem slot_fp (D : Draws k) {x : BitString → BitString} {s : BitString → ℕ}
    (hx : x∈FP) (hs : UnaryFn s) (i : ℕ) :
    UnaryFn (fun z => slot D (x z) (s z) i) := by
  have d := (unary_of_machine D.count_time).comp hx
  exact (hs.div (power d i)).mod d

/--
---
conclusion: Lax641446.PrimaryWriters.repeated
---
The public seed has one base-$d$ digit for each factor. A query address
specifies a factor and its offset. The Boolean table of the conjunction
is a fixed finite function of the individual tables.
-/
theorem repeated (D : Draws k) (n : ℕ) :
    ∃ P : Draws (n*k), ∀ {b d : ℕ} (draw : Fin d → Program b k) (x : BitString),
      Reads D x draw → Reads P x (repeatDraw n draw) := by
  let P : Draws (n*k) := {
    bits := D.bits
    count := fun z => D.count z ^ n
    query := fun x s j =>
      let i : Fin n × Fin k := finProdFinEquiv.symm j
      D.query x (slot D x s i.1) i.2
    test := fun x s => conjunctionCode k n (fun i => D.test x (slot D x s i))
    bits_time := D.bits_time
    count_time := machine_of_unary (power (unary_of_machine D.count_time) n)
    query_time := fun j => indexed_one fun hx hs =>
      call1 (D.query_time (finProdFinEquiv.symm j).2) hx (slot_fp D hx hs (finProdFinEquiv.symm j).1)
    test_time := by
      apply indexed_one
      intro x s hx hs
      dsimp only [conjunctionCode]
      apply finite_sum
      intro p
      exact UnaryFn.ite (finite_all fun i => FPPred.eq
        (call1 D.test_time hx (slot_fp D hx hs i)) (UnaryFn.const _)) (UnaryFn.const _) (UnaryFn.const 0) }
  refine ⟨P,?_⟩
  intro b d draw x h
  have digit (s : Fin (d^n)) (i : Fin n) :
      slot D x s i = (finFunctionFinEquiv.symm s i).val := by
    rw [slot,h.count]
    rfl
  refine ⟨h.bits,congrArg (· ^ n) h.count,?_,?_⟩
  · intro s j
    dsimp only [P]
    rw [digit,h.query]
    rfl
  · intro s
    dsimp only [P]
    simp only [digit,h.test]
    exact conjunction_eq (fun i => (draw (finFunctionFinEquiv.symm s i)).test)

/--
---
conclusion: Lax641446.PrimaryWriters.repeated_law
---
Expansion into digits converts the uniform weight into the product
of the individual uniform weights. Evaluating the concatenated program
takes the conjunction of their evaluations. The product pushforward
therefore gives the specified primary law.
-/
theorem repeated_law (n : ℕ) (hd : 0<d) (draw : Fin d → Program b k) :
    predicateLaw (pow_pos hd n) (repeatDraw n draw) = productLaw (predicateLaw hd draw) n := by
  let Q := uniform (Fin d) ⟨⟨0,hd⟩⟩
  let read (i : Fin d) := (draw i).eval
  have law : sampled (fun _ : Fin n => predicateLaw hd draw) =
      mapLaw (sampled (fun _ : Fin n => Q)) (fun s i => read (s i)) :=
    (products (fun _ : Fin n => Q) read).symm
  apply law_eq
  intro f
  rw [productLaw,law,predicateLaw,mean_map,mean_map,mean_map]
  let value (r : Fin n → Fin d) := (1/(↑(d^n):ℝ))*f (conjunction fun i => read (r i))
  refine Eq.trans ?_ ((finFunctionFinEquiv.symm.sum_comp value).trans ?_)
  · unfold mean
    apply Finset.sum_congr rfl
    intro s _
    simp only [value,uniform,Fintype.card_fin]
    congr 2
    funext w
    rw [repeatDraw,Lax641446.PrimitivePrograms.combine]
    rfl
  · unfold mean
    apply Finset.sum_congr rfl
    intro s _
    simp only [value,sampled,Q,uniform,Fintype.card_fin,Finset.prod_const,Finset.card_univ,
      Nat.cast_pow,div_pow,one_pow]

open Lax641446.ScoreTestParameters Lax641446.PresentedTrials

theorem uniform_draw (ht : 0<t) (D : Fin t → Draws k) (n : ℕ) :
    ∃ P : Draws (n*k), ∀ {b : ℕ} (S : Primitive b) (x : BitString),
      (∀ h : Nonempty (Fin S.types), S.mix = uniform _ h) → Covers D S x →
      ∃ (d : ℕ) (hd : 0<d) (f : Fin d → Program b (n*k)), Reads P x f ∧
        predicateLaw hd f = productLaw (mixture S) n ∧ d = (t*∏ i, (D i).count x)^n := by
  obtain ⟨M,hm⟩ := Lax641446.PrimaryWriters.mixed ht D
  obtain ⟨P,hp⟩ := Lax641446.PrimaryWriters.repeated M n
  refine ⟨P,?_⟩
  rintro b S x mix ⟨e,sizes,hd,draw,h⟩
  subst t
  have read (i) : Reads (D i) x (draw i) := (h i).1
  have pos := Nat.mul_pos ht (Finset.prod_pos (s:=Finset.univ) fun i _ => hd i)
  refine ⟨_,pow_pos pos n,repeatDraw n (pick draw),hp _ _ (hm _ _ read),?_,?_⟩
  · rw [Lax641446.PrimaryWriters.repeated_law n pos,Lax641446.PrimaryWriters.mixture_law S ht (mix _) hd draw (fun i => (h i).2)]
  · simp only [fun i => (read i).count]

private theorem install {C : Common} {mix lo up bd : ℝ} {F : Formula}
    (E : Presentation C mix lo up bd F) (P : Draws C.queries)
    (hd : 0<d) (f : Fin d → Program E.bits C.queries) (read : Reads P (encodeFormula F) f)
    (law : predicateLaw hd f = productLaw (mixture E.M.system) C.length) :
    ∃ E' : Presentation C mix lo up bd F, Reads P (encodeFormula F) E'.publicSeeds.primary ∧
      E'.bits=E.bits ∧ E'.publicSeeds.count=d := by
  let Q := uniform (Fin d) ⟨⟨0,hd⟩⟩
  have eq : mapLaw (mapLaw Q f) Program.eval = Lax641446.WidthThreshold.vertical E.M none := by
    have comp : mapLaw (mapLaw Q f) Program.eval = predicateLaw hd f := by
      apply law_eq
      intro g
      simp only [Q,predicateLaw,mean_map]
    rw [comp,law,Lax641446.WidthThreshold.vertical,E.length_eq]
  let A : Sampler E.M C.queries := ⟨mapLaw Q f,E.sampler.fresh,eq,E.sampler.fresh_law⟩
  let seeds : UniformSeeds A :=
    ⟨d,hd,f,rfl,E.publicSeeds.freshCount,E.publicSeeds.freshPos,E.publicSeeds.fresh,E.publicSeeds.fresh_eq⟩
  exact ⟨{ E with sampler := A, publicSeeds := seeds },read,rfl,rfl⟩

/--
---
conclusion: Lax641446.PrimaryWriters.primary
---
The primitive system supplied by the formula uses a uniform type law.
Use the mixed draw in each coordinate of the fixed conjunction. Replace
the original abstract primary seed by this sampler and retain the fresh
endpoint laws. The new presentation has the required primary law,
unchanged bit positions and an explicit seed count.
-/
theorem primary {C : Common} {mix lo up bd : ℝ} (ht : 0<t) (D : Fin t → Draws k)
    (len : C.queries=C.length*k) (E : ∀ F, Presentation C mix lo up bd F)
    (reads : ∀ F, Covers D (E F).M.system (encodeFormula F)) :
    ∃ (P : Draws C.queries) (E' : ∀ F, Presentation C mix lo up bd F),
      ∀ F, Reads P (encodeFormula F) (E' F).publicSeeds.primary ∧
        (E' F).bits=(E F).bits ∧ (E' F).publicSeeds.count =
          (t * ∏ i, (D i).count (encodeFormula F))^C.length := by
  have run := uniform_draw ht D C.length
  rw [←len] at run
  obtain ⟨P,hP⟩ := run
  have each (F : Formula) :
      ∃ E' : Presentation C mix lo up bd F, Reads P (encodeFormula F) E'.publicSeeds.primary ∧
        E'.bits=(E F).bits ∧ E'.publicSeeds.count = (t * ∏ i, (D i).count (encodeFormula F))^C.length := by
    have unif : ∀ h : Nonempty (Fin (E F).M.system.types), (E F).M.system.mix = uniform _ h := by
      rw [(E F).source]
      intro h
      rfl
    obtain ⟨d,hd,f,hf,eq,n⟩ := hP _ _ unif (reads F)
    rw [←n]
    exact install (E F) P hd f hf eq
  choose E' h using each
  exact ⟨P,E',h⟩

end
end Lax641446Proofs.PrimaryWriters
