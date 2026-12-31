import Lax641446.FreshWriters
import Lax641446Proofs.ConjunctionWriters

namespace Lax641446Proofs.FreshWriters
open Lax641446.GapReduction Lax641446.DemandWriters Lax641446.QuestionWriters
open Lax641446.ExteriorSelection Lax641446.PrimitiveFamily Lax641446.PrimitiveWriters
open Lax641446.ScoreTestParameters Lax641446.PrimaryWriters Lax641446.ScorePathMenu
open Lax641446.FourCalibration Lax641446.FreshWriters Lax641446.PrefixLaws
open Lax641446.DemandTemplate Lax641446.TargetWriters Lax641446.ScoreCells
open Lax641446.PresentedTrials Lax641446.WidthThreshold Lax641446.PrimitivePrograms
open Lax641446Proofs.PrimitivePrograms Lax641446Proofs.PrefixLaws
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {b k n t o c : ℕ} {ar : Fin n → ℕ}

private theorem diagonal {D : Draws k} {x : BitString} {L : Law (Predicate b)} (h : Single D x L) :
    Joint D D x (mapLaw L (fun r => (r,r))) := by
  obtain ⟨_,hd,f,r,rfl⟩ := h
  refine ⟨_,hd,f,f,r,r,law_eq _ _ (fun g => ?_)⟩
  simp only [predicateLaw,pairLaw,mean_map]

/--
---
conclusion: Lax641446.FreshWriters.menu
---
Number modes by their type indices, order indices and context.
A vertical draw repeats the same conjunction on both sides.
An ordered draw retains the joint first factor. Amplitude modes
share an independent draw from the primary law.
-/
theorem menu (F : Draws 4) (ht : 0<t) (V : Fin t → Draws k) (U : Fin o → Draws k × Draws k) (c : ℕ) :
    ∃ (P : Draws ((c+1)*k)) (R : Key t o c → Draws ((c+1)*k) × Draws ((c+1)*k)),
      ∀ {b : ℕ} (M : Tests b) (x : BitString), M.context=c → F.bits x=b →
        (∀ h : Nonempty (Fin M.system.types), M.system.mix=uniform _ h) →
        Covers V M.system x → Pairs U M.system x → Ready P R M x := by
  obtain ⟨P,hP⟩ := PrimaryWriters.uniform_draw ht V (c+1)
  have vs (s : Fin (c+1) → Fin t) := Lax641446.ConjunctionWriters.conjunctions F (fun i => V (s i))
  have os (j : Fin o) (s : Fin c → Fin t) := Lax641446.ConjunctionWriters.ordered F (U j).1 (U j).2 (fun i => V (s i))
  choose W hW using vs
  choose Y Z hYZ using os
  let R : Key t o c → Draws ((c+1)*k) × Draws ((c+1)*k)
    | .inl none => (P,P)
    | .inl (some s) => (W s,W s)
    | .inr (.inl ((j,s),_)) => (Y j s,Z j s)
    | .inr (.inr _) => (P,P)
  refine ⟨P,R,?_⟩
  intro b M x ec hb mix cov pairs
  obtain ⟨d,hd,u,read,law,_⟩ := hP _ _ mix cov
  obtain ⟨et,sizes,pos,f,ok⟩ := cov
  obtain ⟨eo,ok'⟩ := pairs
  subst t o c
  have one (i : Fin M.system.types) : Single (V i) x (M.system.law i) :=
    ⟨_,pos i,f i,(ok i).1,(ok i).2⟩
  have base : Single P x (vertical M none) := ⟨d,hd,u,read,law⟩
  refine ⟨rfl,rfl,rfl,base,?_⟩
  rintro (v|⟨⟨j,s⟩,sg⟩|sg)
  · cases v with
    | none => exact diagonal base
    | some s => exact diagonal (hW s _ x hb (fun i => one (s i)))
  · exact hYZ j s _ _ x hb (ok' j) (fun i => one (s i))
  · exact diagonal base

variable {C : Common} {mix lo up bd : ℝ}

private theorem install {F : Formula} (E : Presentation C mix lo up bd F)
    (P : Draws C.queries) (R : Key t o c → Draws C.queries × Draws C.queries)
    {D : Draws 4} {T : ∀ i, Draws (ar i)} (input : Inputs D T E.D (encodeFormula F))
    (ready : Ready P R E.M (encodeFormula F)) :
    ∃ E' : Presentation C mix lo up bd F, Public P R E' ∧ E'.bits=E.bits ∧ Inputs D T E'.D (encodeFormula F) := by
  obtain ⟨et,eo,ec,⟨d,hd,u,read,law⟩,fresh⟩ := ready
  unfold Joint at fresh
  choose sizes pos v w l r pair using fresh
  let A : Sampler E.M C.queries := {
    primary := mapLaw (uniform (Fin d) ⟨⟨0,hd⟩⟩) u
    fresh := fun m => mapLaw (uniform (Fin (sizes m)) ⟨⟨0,pos m⟩⟩) (fun j => (v m j,w m j))
    primary_law := by
      rw [← law]
      exact law_eq _ _ (fun g => by simp only [mean_map,predicateLaw])
    fresh_law := by
      intro m
      rw [← pair m]
      exact law_eq _ _ (fun g => by simp only [mean_map,pairLaw,pairEval]) }
  let S : UniformSeeds A := ⟨d,hd,u,rfl,sizes,pos,fun m j => (v m j,w m j),fun _ => rfl⟩
  exact ⟨{ E with sampler := A, publicSeeds := S },⟨et,eo,ec,read,fun m => ⟨l m,r m⟩⟩,rfl,input⟩

theorem retaining (D : Draws 4) (T : ∀ i, Draws (ar i))
    (room : 8≤k) (pos : ∀ i, 0<ar i) (fit : ∀ i, ar i≤k) (len : C.queries=C.length*k)
    (E : ∀ F, Presentation C mix lo up bd F) (h : ∀ F, Inputs D T (E F).D (encodeFormula F)) :
    ∃ (P : Draws C.queries)
      (R : Key (Fintype.card (Node n ar)) (Fintype.card (Arrow n ar)) (C.length-1) →
        Draws C.queries × Draws C.queries)
      (E' : ∀ F, Presentation C mix lo up bd F),
      ∀ F, Public P R (E' F) ∧ (E' F).bits=(E F).bits ∧ Inputs D T (E' F).D (encodeFormula F) := by
  obtain ⟨V,U,good⟩ := Lax641446.PrimitiveWriters.primitive D T room pos fit
  have ht : 0<Fintype.card (Node n ar) := Fintype.card_pos_iff.mpr ⟨.inl .one⟩
  have run := Lax641446.FreshWriters.menu D ht V U (C.length-1)
  have eq : C.length-1+1=C.length := by have := C.length_ge; omega
  have dim : (C.length-1+1)*k=C.queries := by rw [eq,← len]
  rw [dim] at run
  obtain ⟨P,R,hR⟩ := run
  have each (F : Formula) : ∃ E' : Presentation C mix lo up bd F, Public P R E' ∧ E'.bits=(E F).bits ∧ Inputs D T E'.D (encodeFormula F) := by
    have hc : (E F).M.context=C.length-1 := by rw [← (E F).length_eq]; omega
    have hb : D.bits (encodeFormula F)=(E F).bits := by
      obtain ⟨_,_,_,_,r⟩ := (h F).tuple
      exact r.bits
    obtain ⟨v,u⟩ := good _ _ (h F)
    rw [← (E F).source] at v u
    have unif : ∀ h : Nonempty (Fin (E F).M.system.types), (E F).M.system.mix = uniform _ h := by
      rw [(E F).source]
      intro h
      rfl
    exact install (E F) P R (h F) (hR _ _ hc hb unif v u)
  choose E' hE using each
  exact ⟨P,R,E',hE⟩

/--
---
conclusion: Lax641446.FreshWriters.programs
---
Install both the primary and fresh program laws in the same
presentation. The formula, bit system and test parameters stay
fixed. Each program at a public seed is now read by the designated
polynomial-time algorithm for that mode.
-/
theorem programs (D : Draws 4) (T : ∀ i, Draws (ar i))
    (room : 8≤k) (pos : ∀ i, 0<ar i) (fit : ∀ i, ar i≤k) (len : C.queries=C.length*k)
    (E : ∀ F, Presentation C mix lo up bd F) (h : ∀ F, Inputs D T (E F).D (encodeFormula F)) :
    ∃ (P : Draws C.queries)
      (R : Key (Fintype.card (Node n ar)) (Fintype.card (Arrow n ar)) (C.length-1) →
        Draws C.queries × Draws C.queries)
      (E' : ∀ F, Presentation C mix lo up bd F),
      ∀ F, Public P R (E' F) ∧ (E' F).bits=(E F).bits := by
  obtain ⟨P,R,E',hE⟩ := retaining D T room pos fit len E h
  exact ⟨P,R,E',fun F => ⟨(hE F).1,(hE F).2.1⟩⟩

end
end Lax641446Proofs.FreshWriters
