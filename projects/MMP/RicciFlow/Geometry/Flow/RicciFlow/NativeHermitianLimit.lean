/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
import RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

/-! # Lower semicontinuity from convergence of scalar tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
universe uE
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The test support must eventually be inside the domains. There is
no demand on derivatives of the varying functions in this limit. -/
def nativeScalarTestLimit (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (O : ℕ → Set M) (u : ℕ → M → ℝ) (v : M → ℝ) : Prop :=
  let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
  ∀ Q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, HasCompactSupport Q →
    (∀ᶠ j in atTop, tsupport (Q : M → ℝ) ⊆ O j) →
    Tendsto (fun j => ∫ x, u j x * Q x ∂μ) atTop (𝓝 (∫ x, v x * Q x ∂μ))

/-- Spatial lower semicontinuity at a fixed physical clock. -/
def nativeHermitianLowerContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ (O Ω : ℕ → Set M) (u : ℕ → M → ℝ) (v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
      (w : ℕ → ℝ),
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let H := fun f => tensorSq g (hermitianHessian g f)
    let L := liminf (fun j => ENNReal.ofReal (w j)) atTop
    (∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1)) →
    (∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∈ Ω j) →
    (∀ j, ∀ x ∈ O j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j) x) →
    nativeScalarTestLimit g O u v →
    (∀ j, Integrable (H (u j)) (μ.restrict (Ω j)) ∧ (∫ x in Ω j, H (u j) x ∂μ) ≤ w j) →
    L < ⊤ → Integrable (H v) μ ∧ (∫ x, H v x ∂μ) ≤ L.toReal

/-- The action bound passes to the smooth field with precisely the
same constant. No measurability of an infimum over test functions is needed. -/
def nativeHermitianLimitContract (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ν : Measure ℝ) (O Ω : ℕ → Set M) (u : ℕ → ℝ → M → ℝ)
      (v : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (A : ℝ),
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let H := fun t f => tensorSq (g t) (hermitianHessian (g t) f)
    (∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1)) →
    (∀ᵐ t ∂ν, IsKahler (g t) ∧ (∀ᵐ x ∂m t, ∀ᶠ j in atTop, x ∈ Ω j) ∧
      (∀ j, ∀ x ∈ O j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j t) x) ∧
      nativeScalarTestLimit (g t) O (fun j => u j t) (v t)) →
    (∀ j, nativeActionBound ν (fun t => (m t).restrict (Ω j)) (fun t => H t (u j t)) A) →
    nativeActionBound ν m (fun t => H t (v t)) A

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- One actual killed path, including its initial L² trace and the equation
on the strict open domain. -/
def nativeKilledMember {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (c : ℝ) {T : ℝ} (hT : 0 < T)
    (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ) (f : M → ℝ) (B : ℝ) (U : ℝ → M → ℝ) : Prop :=
    let W := nativeStrictSublevel ρ l
    let g := fun t => S.family.metric (c - T + t)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) W.isOpen)
    let SW := solutionOnRestrictOpen S W
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) W (SW.family.metric c)
    ∃ (F : NativeSlabEvolution (c := c) SW hT), ∃ Y u w,
      nativeForwardHeatPath SW hT F Y u ∧ nativeForwardBalance SW hT F Y u ∧
      nativeForwardRepresentative SW hT (c := c) u w ∧
      (u ⟨0, le_rfl, hT.le⟩ : W → ℝ) =ᵐ[μ] (fun x => f (x : M)) ∧
      (∀ t, U t = nativeSublevelLift W (w t)) ∧
      (∀ t ∈ Ioo 0 T, nativeSublevelJetAgreement (g t) ρ l (w t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, |U t x| ≤ B) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : W, HasDerivAt (fun r => w r x)
        (laplacian (LeviCivita (SW.family.metric (c - T + t)))
          (SW.family.metric (c - T + t)) (w t) x) t)

open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
open private time_fatou from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
local notation "Met" => SmoothRiemannianMetric 𝓘(ℝ, E) M

private lemma pass_affine {a : ℝ} {r w : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 a))
    (hb : ∀ᶠ j in atTop, 2 * r j - a ≤ w j)
    (hl : liminf (fun j => ENNReal.ofReal (w j)) atTop < ⊤) :
    a ≤ (liminf (fun j => ENNReal.ofReal (w j)) atTop).toReal := by
  have h : Tendsto (fun j => 2 * r j - a) atTop (𝓝 a) := by
    have he : 2 * a - a = a := by ring
    simpa only [he] using ((hr.const_mul 2).sub_const a)
  have hu := (ENNReal.tendsto_ofReal h).liminf_eq
  have hd : ENNReal.ofReal a ≤ liminf (fun j => ENNReal.ofReal (w j)) atTop := by
    rw [← hu]
    exact liminf_le_liminf (hb.mono fun _ hj => ENNReal.ofReal_le_ofReal hj)
  rcases le_total a 0 with ha | ha
  · exact ha.trans ENNReal.toReal_nonneg
  · exact (ENNReal.toReal_ofReal ha).symm.trans_le (ENNReal.toReal_mono hl.ne hd)

private lemma compact_lower (g : Met) (hg : IsKahler g) {O Ω : ℕ → Set M}
    {u : ℕ → M → ℝ} {v : Sc} {w : ℕ → ℝ}
    (hs : ∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1))
    (hu : ∀ j, ∀ x ∈ O j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u j) x)
    (hv : nativeScalarTestLimit g O u v)
    (χ : Sc) (hk : HasCompactSupport χ) (hp : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχ : ∀ᶠ j in atTop, tsupport (χ : M → ℝ) ⊆ O j) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let H := fun f => tensorSq g (hermitianHessian g f)
    let L := liminf (fun j => ENNReal.ofReal (w j)) atTop
    (∀ j, Integrable (H (u j)) (μ.restrict (Ω j)) ∧ (∫ x in Ω j, H (u j) x ∂μ) ≤ w j) →
    L < ⊤ → Integrable (fun x => χ x * H v x) μ ∧
      (∫ x, χ x * H v x ∂μ) ≤ L.toReal := by
  intro μ H L hw hl
  obtain ⟨Q, hQ, hi, he, hm⟩ := native_hermitian_minorant g hg v χ hk hp
  have hq : HasCompactSupport Q :=
    hk.of_isClosed_subset (isClosed_tsupport _) hQ.1
  have ht := hv Q hq (hχ.mono fun _ h => hQ.1.trans h)
  rw [he] at ht
  refine ⟨hi, pass_affine ht ?_ hl⟩
  filter_upwards [hχ] with j hj
  exact (hm (O j) (Ω j) (hs j).1 (hs j).2.1.measurableSet hj (hs j).2.2.1
    (u j) (hu j) (hw j).1).trans (hw j).2

/-- At a fixed clock, first take the lower limit against a fixed
compact cutoff, then let its support exhaust the full-measure locus. -/
theorem native_hermitian_lower (g : Met) : nativeHermitianLowerContract g := by
  intro hg O Ω u v w μ H L hs hΩ hu hv hw hl
  have he (n : ℕ) := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
    (I := 𝓘(ℝ, E)) (hs n).2.1 (hs (n + 1)).1 (hs n).2.2.2
  choose χ hχ hk ht hp ho using he
  let f := fun n x => χ n x * H v x
  have hm : Monotone O := monotone_nat_of_le_succ fun j =>
    (hs j).2.2.1.trans (hs j).2.2.2
  have hb (n : ℕ) : Integrable (f n) μ ∧ (∫ x, f n x ∂μ) ≤ L.toReal := by
    refine compact_lower g hg hs hu hv ⟨χ n, hχ n⟩ (hk n) (hp n) ?_ hw hl
    filter_upwards [eventually_ge_atTop (n + 1)] with j hj
    exact (ht n).trans (hm hj)
  have htend : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (H v x)) := by
    filter_upwards [hΩ] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    have he' : χ n x = 1 :=
      ((eventually_nhdsSet_iff_forall.mp (ho n)) x hn).self_of_nhds
    simp only [f, he', one_mul]
  have he' : liminf (fun _ : ℕ => ENNReal.ofReal L.toReal) atTop = L := by
    exact (tendsto_const_nhds (x := ENNReal.ofReal L.toReal)).liminf_eq.trans
      (ENNReal.ofReal_toReal hl.ne)
  have hlim := mass_limit μ f (H v) (fun _ => L.toReal)
    (fun n => ⟨(hb n).1, ae_of_all _ fun x =>
      mul_nonneg (hp n x).1 (tensorSq_nonneg g _ x), (hb n).2⟩)
    htend (he'.trans_lt hl)
  rw [he'] at hlim
  exact ⟨hlim.1, hlim.2.2⟩

/-- Fatou in time on the majorants of the actual varying-domain actions. -/
theorem native_hermitian_limit (g : ℝ → Met) : nativeHermitianLimitContract g := by
  intro ν O Ω u v A m H hs ht hF
  choose w hi hb hw using hF
  have hn (j) : ∀ᵐ t ∂ν, 0 ≤ w j t :=
    (hw j).mono fun _ h => (integral_nonneg_of_ae h.2.1).trans h.2.2
  let L := fun t => liminf (fun j => ENNReal.ofReal (w j t)) atTop
  have hm : AEMeasurable L ν :=
    AEMeasurable.liminf fun j => (hi j).1.aemeasurable.ennreal_ofReal
  obtain ⟨hfin, hbound⟩ := time_fatou ν w hi hn (tendsto_const_nhds (x := A)) hb
  have hp : 0 ≤ A := (integral_nonneg_of_ae (hn 0)).trans (hb 0)
  refine ⟨fun t => (L t).toReal, ?_, ?_, ?_⟩
  · refine ⟨hm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
      lintegral_congr_ae (ofReal_toReal_ae_eq hfin)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_toReal hm hfin, ← ENNReal.toReal_ofReal hp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  filter_upwards [ht, hfin, ae_all_iff.mpr hw] with t ht' hl h
  obtain ⟨hg, hΩ, hu, hv⟩ := ht'
  obtain ⟨hj, he⟩ := native_hermitian_lower (g t) hg O Ω (fun j => u j t)
    (v t) (fun j => w j t) hs hΩ hu hv (fun j => ⟨(h j).1, (h j).2.2⟩) hl
  exact ⟨hj, ae_of_all _ fun x => tensorSq_nonneg (g t) _ x, he⟩

end DifferentialGeometry.PDE.RicciFlow
end
