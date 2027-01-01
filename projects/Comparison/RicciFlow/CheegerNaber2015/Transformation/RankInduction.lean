/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ExpandingCorrection
import RicciFlow.CheegerNaber2015.Transformation.BlowupPrefix
import RicciFlow.CheegerNaber2015.Transformation.FailureBlowup
import RicciFlow.CheegerNaber2015.Transformation.PrefixScale
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Induction on the number of splitting coordinates

A persistent failure gives an expanding sequence above the full geometric
singular scale. The induction hypothesis on the shorter original maps applies
there by monotonicity of the prefix scale. After rescaling and choosing the
prefix reference coordinates, the last-row correction contradicts failure
on the expanding sequence's unit ball.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory Matrix

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- For any number of coordinates, an improving sequence of original radius-two
splittings eventually admits a positive triangular normalization on every positive
half-ball radius above its own geometric singular scale. The target tolerance is fixed
before the sequence index and the radius. -/
theorem eventually_componentSplitting_transformations_of_rank
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) :
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (g : ∀ i, SmoothRiemannianMetric I (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
      (p : ∀ i, M i),
      (∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (p i) 3)
        (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) →
      ∀ (u : ∀ i, Fin k → M i → ℝ) (δ : ℕ → ℝ) (_ : Tendsto δ atTop (𝓝 0))
        (hu : ∀ i, IsComponentSplittingOnBall (g i) (u i) (p i) 2 (δ i))
        (x : ∀ i, M i) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
        (hu i).singularScale (hg i) (hx i) ≤ r →
        ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
          IsComponentSplittingOnBall (g i) (fun a y => ∑ b, A a b * u i b y) (x i) r ε := by
  classical
  induction k with
  | zero =>
    intro M _ _ _ _ _ _ _ g hg p _ u δ _ hu x hx ε hε
    apply Eventually.of_forall
    intro i r hr _ _
    obtain ⟨h0, hfin⟩ := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (x i) hr
    refine ⟨1, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      hr, hε, h0, hfin, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
  | succ k ih =>
    intro M _ _ _ _ _ _ _ g hg p hRic u δ hδ hu x hx ε hε
    let s := fun i => (hu i).singularScale (hg i) (hx i)
    let up := fun i (a : Fin k) => u i a.castSucc
    have hup (i : ℕ) : IsComponentSplittingOnBall (g i) (up i) (p i) 2 (δ i) :=
      (hu i).reindex ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    have hsp (i : ℕ) : (hup i).singularScale (hg i) (hx i) ≤ s i :=
      harmonicMapSingularScale_prefix_le (x i) (δ i) (1 / 2)
        ((hg i).isCompact_closure_ball _ _) ((hu i).harmonic_near_halfBall (hx i)) (Nat.le_succ k)
    have hp (e : ℝ) (he : 0 < e) : ∀ᶠ i in atTop, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → s i ≤ r →
        ∃ C : Matrix (Fin k) (Fin k) ℝ, C.IsLowerTriangular ∧ (∀ a, 0 < C a a) ∧
          IsComponentSplittingOnBall (g i) (fun a y => ∑ b, C a b * u i b.castSucc y)
            (x i) r e := by
      filter_upwards [ih M g hg p hRic up δ hδ hup x hx e he] with i hi r hr hh hs
      exact hi r hr hh ((hsp i).trans hs)
    obtain ⟨η, hη, hηε, _, hcorrect⟩ := exists_pos_expanding_full_correction (I := I) hn k hε
    by_contra hnot
    obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hnot)
    have hfail (i : ℕ) :
        (componentSplittingFailureRadii (g (ns i)) (u (ns i)) (x (ns i))
          (s (ns i)) η).Nonempty := by
      by_contra hnone
      apply hbad i
      intro r hr hh hs
      by_contra hno
      apply hnone
      refine ⟨r, hr, hh, hs, ?_⟩
      rintro ⟨C, hCt, hCp, hC⟩
      exact hno ⟨C, hCt, hCp, hC.mono hηε⟩
    obtain ⟨r, hr, A, B, hrzero, hsr, hA, hfam, hscale, hbadunit⟩ :=
      exists_expanding_family_of_singularScale_failures (fun i => M (ns i))
        (fun i => g (ns i)) (fun i => hg (ns i)) (fun i => p (ns i)) (fun i => hRic (ns i))
        (fun i => u (ns i)) (hδ.comp hns) (fun i => hu (ns i))
        (fun i => x (ns i)) (fun i => hx (ns i)) hη hfail
    obtain ⟨C, hC, hprefix⟩ := exists_improving_prefix_of_original_transformations
      (fun i => M (ns i)) (fun i => g (ns i)) (fun i => x (ns i)) (fun i => u (ns i))
      (fun i => s (ns i)) r hr hrzero (Eventually.of_forall hsr) A
      (fun i => (hA i).1) (fun i => (hA i).2) (fun e he => hns.eventually (hp e he))
    have hunit := hcorrect hfam C (Eventually.of_forall hC) hprefix
      (fun i => (hu (ns i)).tolerance_pos.le) (hδ.comp hns) hscale 1 zero_lt_one η hη
    obtain ⟨i, hgood, hno⟩ := (hunit.and hbadunit).exists
    exact hno hgood

end DifferentialGeometry
