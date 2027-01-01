/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceProfileMass
import RicciFlow.VolumeDichotomy.ClosedLineThreeCutoffProfileVariation
import RicciFlow.VolumeDichotomy.ClosedLineSpatialCutoffLimits
import RicciFlow.VolumeDichotomy.ClosedLineCompactProfileLaw

/-! # Heat transport preserves the distribution of the actual kernel density

The earlier time and open subset of its regular slice stay fixed. The later
pole may move. The inner estimate uses ordinary volume on the earlier slice.
The outer and compact cutoff estimates use the mass of each actual kernel.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open Bamler Bamler.MetricFlow RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) :
    MeasurableSpace V := borel V
private local instance {X : Type*} [TopologicalSpace X] (V : Opens X) : BorelSpace V := ⟨rfl⟩


/-- A vanishing inner-shell flux, cutoffs at infinity and compact orbital tests
identify the density laws at the two ends of each closed pole interval. -/
theorem closedRegularSlice_density_law_of_cutoff_transport
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (t : I) (p : ℝ → F.SpaceTime)
    (before : ∀ q, (t : ℝ) < (p q).time) (n : ℕ) (V : Opens (SliceManifold F t n))
    [SigmaCompactSpace V] (u : V → ℝ) (su : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u)
    {J : Set ℝ} (hJ : IsOpen J) {a b : ℝ} (hab : a ≤ b) (seg : Icc a b ⊆ J)
    (χ β : ℕ → V → ℝ) (sχ : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (χ j))
    (sβ : ∀ R, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (β R))
    (unitχ : ∀ j x, χ j x ∈ Icc 0 1) (unitβ : ∀ R x, β R x ∈ Icc 0 1)
    (S : ℕ → ℕ → ℝ) (small : ∀ R, Tendsto (S R) atTop (𝓝 0))
    (O : ℕ → ℝ) (outerSmall : Tendsto O atTop (𝓝 0)) (posO : ∀ R, 0 ≤ O R) :
    let g := (SliceManifold.metric F t n).restrictOpen V
    let e := SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : V → _)
    let k (q : ℝ) (x : V) := F.regularPartHeatKernel (p q) (x.val : F.regularPart)
    let μ (q : ℝ) := (F.kernel t (p q).time (before q).le (p q).point).comap e
    let m := riemannianVolumeMeasure (𝓡 n) V g
    let D (f : V → ℝ) (x : V) := g.inner x (gradientFun g u x) (gradientFun g f x)
    (∀ x, laplacian (LeviCivita g) g u x = 0) → ClosedLineKernelTransport g u J k →
    (∀ q ∈ Icc a b, ∀ᵐ x ∂μ q, ∀ᶠ R in atTop, β R x = 1) →
    (∀ q ∈ Icc a b, ∀ᵐ x ∂μ q, ∀ᶠ j in atTop, χ j x = 1) →
    (∀ R x, |D (β R) x| ≤ O R) →
    (∀ R j (K : Set V), IsCompact K → ∀ T : ℝ, 0 < T → ∃ ψ : V → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧
      (∀ x ∈ K, ψ x = 1) ∧ ∀ x, |χ j x * β R x * D ψ x| ≤ 1 / T) →
    (∀ R, ∀ᶠ j in atTop, ∀ (ψ w : V → ℝ) (Y : ℝ),
      Continuous ψ → (∀ x, ψ x ∈ Icc 0 1) → Continuous w → 0 ≤ Y → (∀ x, |w x| ≤ Y) →
      let flux (x : V) := w x * (ψ x * β R x * D (χ j) x)
      Integrable flux m ∧ |∫ x, flux x ∂m| ≤ Y * S R j) →
    (μ a).map (k a) = (μ b).map (k b) := by
  classical
  intro g e k μ m D harmonic transport outerCover innerCover outer orbit shell
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace (SliceManifold F t n) := borelSpace_borelOf _
  let : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) V
  let prob (q : ℝ) : IsProbabilityMeasure (F.kernel t (p q).time (before q).le (p q).point) :=
    (F.kernelProbability t (p q).time (before q).le (p q).point).property
  let fin (q : ℝ) : IsFiniteMeasure (μ q) :=
    inferInstanceAs (IsFiniteMeasure ((F.kernel t (p q).time (before q).le (p q).point).comap e))
  have cont (q : ℝ) : Continuous (k q) :=
    (closedRegularSlice_actual_kernel_density hI hIn hIl (p q) t (before q) n).1.comp
      continuous_subtype_val
  apply closedLine_density_law_of_compact_profile_integrals (μ a) (μ b) (k a) (k b)
    (cont a).measurable (cont b).measurable
  intro G sG suppG
  obtain ⟨B,Y,hB,hY,bnd,height⟩ := closedLine_compact_profile_bounds G sG suppG
  let w (q : ℝ) (x : V) := G (k q x)
  let K := CompactExhaustion.choice V
  have integrable (q : ℝ) : Integrable (w q) (μ q) :=
    (integrable_const (μ := μ q) B).mono' (sG.continuous.comp (cont q)).aestronglyMeasurable
      (.of_forall fun x => bnd (k q x))
  apply closedLine_slice_pairing_equal_of_exhausted_shell_variation K hab μ w
    (fun q _ => integrable q) β χ (fun R => ⟨(sβ R).continuous.measurable,unitβ R⟩)
    (fun j => ⟨(sχ j).continuous.measurable,unitχ j⟩) outerCover innerCover
    (fun R j => Y * S R j) (fun R => by simpa using (small R).const_mul Y)
    (fun R => B * O R) (by simpa using outerSmall.const_mul B) B
  intro R
  filter_upwards [shell R] with j cost
  intro l
  obtain ⟨ψ,sψ,suppψ,unitψ,onK,along⟩ :=
    orbit R j (K l) (K.isCompact l) ((l : ℝ)+1) (by positivity)
  refine ⟨ψ,sψ.continuous.measurable,unitψ,onK,?_⟩
  have transfer (q : ℝ) :
      (∫ x, ψ x * (χ j x * (β R x * w q x)) ∂μ q) =
        ∫ x, ψ x * (χ j x * (β R x * (k q x * G (k q x)))) ∂m := by
    rw [(closedRegularSlice_open_kernel_integral hI hIn hIl (p q) t (before q) n V
      (fun x => ψ x * (χ j x * (β R x * w q x)))).2]
    apply integral_congr_ae
    exact .of_forall fun x => by dsimp only [w,k]; ring
  intro q hq
  have mass := closedRegularSlice_density_mass_of_open_image hI hIn hIl (p q) t (before q) n V
  have bound := cost ψ (fun x => k q x * G (k q x)) Y sψ.continuous unitψ
    ((cont q).mul (sG.continuous.comp (cont q))) hY (fun x => height (k q x))
  obtain ⟨d,der,bd⟩ := closedLine_three_cutoff_profile_variation g u su harmonic hJ k transport
    G sG hB bnd ψ (χ j) (β R) sψ suppψ (sχ j) (sβ R) unitψ (unitχ j) (seg hq)
    mass.1 mass.2.1 mass.2.2.2 (by positivity) (posO R) along (outer R) bound.1 bound.2
  exact ⟨d,(funext transfer).symm ▸ der,bd⟩

/-- When both kernels give the atlas image full mass, equality of their
density laws on the atlas gives equality of the normalized potential means
on the physical slice. The normalization is the same for poles of the same
time and a fixed earlier slice. -/
theorem closedRegularSlice_potential_means_of_full_mass_density_law
    {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (t : I) (p q : F.SpaceTime)
    (hp : (t : ℝ) < p.time) (hq : (t : ℝ) < q.time) (n : ℕ)
    (V : Opens (SliceManifold F t n)) (A : ℝ) :
    let e := SliceManifold.toSlice (F := F) (n := n) t.2 ∘ (Subtype.val : V → _)
    let μ := F.kernel t p.time hp.le p.point
    let ν := F.kernel t q.time hq.le q.point
    let k (z : F.SpaceTime) (x : F.Slice t) := F.regularPartHeatKernel z ⟨t,x⟩
    let f (z : F.SpaceTime) (x : F.Slice t) := -Real.log (k z x) - A
    μ (range e) = 1 → ν (range e) = 1 →
    (μ.comap e).map (k p ∘ e) = (ν.comap e).map (k q ∘ e) →
    (Integrable (f p) μ ↔ Integrable (f q) ν) ∧
      (∫ x, f p x ∂μ) = ∫ x, f q x ∂ν := by
  intro e μ ν k f fullμ fullν law
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
  let : BorelSpace (SliceManifold F t n) := borelSpace_borelOf _
  let : IsProbabilityMeasure μ := (F.kernelProbability t p.time hp.le p.point).property
  let : IsProbabilityMeasure ν := (F.kernelProbability t q.time hq.le q.point).property
  have he : MeasurableEmbedding e := (SliceManifold.measurableEmbedding_toSlice
    (F := F) (n := n) hI hIn t.2).comp V.isOpenEmbedding'.measurableEmbedding
  have whole (m : Measure (F.Slice t)) [IsProbabilityMeasure m] (hm : m (range e) = 1) :
      (m.comap e).map e = m :=
    (he.map_comap m).trans (Measure.restrict_eq_self_of_ae_mem
      ((mem_ae_iff_prob_eq_one he.measurableSet_range).mpr hm))
  let G (z : ℝ) := -Real.log z - A
  have obs (z : F.SpaceTime) (hz : (t : ℝ) < z.time) : Measurable (k z ∘ e) := by
    have onChart : k z ∘ e = fun x : V => F.regularPartHeatKernel z (x.val : F.regularPart) := by
      funext x
      exact congrArg (F.regularPartHeatKernel z) (SliceManifold.mk_toSlice t.2 x.val)
    rw [onChart]
    exact ((closedRegularSlice_actual_kernel_density hI hIn hIl z t hz n).1.comp
      continuous_subtype_val).measurable
  have compare := closedLine_integral_of_equal_density_laws (μ.comap e) (ν.comap e)
    (k p ∘ e) (k q ∘ e) (obs p hp) (obs q hq) law G (Real.measurable_log.neg.sub_const A)
  constructor
  · calc
      Integrable (f p) μ ↔ Integrable (f p ∘ e) (μ.comap e) := by
        conv_lhs => rw [← whole μ fullμ]
        exact he.integrable_map_iff
      _ ↔ Integrable (f q ∘ e) (ν.comap e) := compare.1
      _ ↔ Integrable (f q) ν := by
        conv_rhs => rw [← whole ν fullν]
        exact he.integrable_map_iff.symm
  · calc
      (∫ x, f p x ∂μ) = ∫ x, f p (e x) ∂μ.comap e := by
        conv_lhs => rw [← whole μ fullμ]
        exact he.integral_map _
      _ = ∫ x, f q (e x) ∂ν.comap e := compare.2
      _ = ∫ x, f q x ∂ν := by
        conv_rhs => rw [← whole ν fullν]
        exact (he.integral_map _).symm

end RicciFlow.VolumeDichotomy
