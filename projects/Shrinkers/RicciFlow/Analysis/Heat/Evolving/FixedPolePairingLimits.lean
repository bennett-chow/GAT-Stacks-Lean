/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Integration.Measure.SignedMovingTest

/-!
# Both endpoint limits for one fixed signed pole

The earlier endpoint uses the signed approximate identity and its absolute
mass bound. The later endpoint uses the original heat kernel's mass and weak
earlier law. Joint continuity of the moving tests is derived from the exact
original kernel smoothness contract in the general normed model.
The candidate is only a later time/space function; no other poles are inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open RicciFlow.Analysis.Integration.Measure
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Signed approximate identity at one prescribed earlier spacetime pole.
The later-variable function need not belong to a family smooth in that pole. -/
def FixedPoleSignedApproximateIdentity (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (s b : ℝ) (y : M) : Prop :=
  (∀ t ∈ Ioc s b, Integrable (u t) (sliceVolume g t)) ∧
  (∃ B ≥ 0, ∀ᶠ t in 𝓝[Ioc s b] s, (∫ x, |u t x| ∂sliceVolume g t) ≤ B) ∧
  (∀ φ : M → ℝ, Continuous φ →
    Tendsto (fun t => ∫ x, u t x * φ x ∂sliceVolume g t)
      (𝓝[Ioc s b] s) (𝓝 (φ y)))

/-- The original all-pole contract supplies the fixed-pole data directly. -/
theorem SignedApproximateIdentity.fixedPole
    {g : ℝ → SmoothRiemannianMetric I M} {P : KernelFunction M} {a b s : ℝ}
    (hP : SignedApproximateIdentity g P a b) (hs : s ∈ Ico a b) (y : M) :
    FixedPoleSignedApproximateIdentity g (fun r z => P z r y s) s b y :=
  ⟨hP.1 s hs y, hP.2.1 s hs y, hP.2.2 s hs y⟩

/-- The signed parametrix pairing tends to the original kernel at its earlier
endpoint. Only smoothness of that kernel is needed for this endpoint. -/
theorem fixedPole_pairing_tendsto_initial
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {u : ℝ → M → ℝ} {y : M} {a b s t : ℝ}
    (hK : KernelSmoothOn (I := I) K a b)
    (hP : FixedPoleSignedApproximateIdentity g u s b y)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    Tendsto (fun r => ∫ z, K x t z r * u r z ∂sliceVolume g r)
      (𝓝[Ioo s t] s) (𝓝 (K x t y s)) := by
  have hsmall : 𝓝[Ioo s t] s ≤ 𝓝[Ioc s b] s :=
    nhdsWithin_mono _ (fun r hr => ⟨hr.1, hr.2.le.trans htb⟩)
  have htest : ContinuousOn (fun q : ℝ × M => K x t q.2 q.1) (Ico a t ×ˢ univ) :=
    (hK.contMDiffOn_fixed_pole htb x).continuousOn
  have hfixed : Continuous (fun z => K x t z s) :=
    htest.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨has, hst⟩, mem_univ z⟩)
  obtain ⟨B, hB, hb⟩ := hP.2.1
  have hu : ∀ᶠ r in 𝓝[Ioo s t] s, Integrable (fun z => u r z) (sliceVolume g r) ∧
      (∫ z, |u r z| ∂sliceVolume g r) ≤ B := by
    filter_upwards [self_mem_nhdsWithin, hb.filter_mono hsmall] with r hr hb'
    exact ⟨hP.1 r ⟨hr.1, hr.2.le.trans htb⟩, hb'⟩
  have hl := tendsto_integral_signed_density_mul_of_continuousOn
    (show s ∈ Ico a t from ⟨has, hst⟩)
    (nhdsWithin_mono s (show Ioo s t ⊆ Ico a t from fun r hr => ⟨has.trans hr.1.le, hr.2⟩))
    (fun r => sliceVolume g r) (fun r z => u r z) (fun r z => K x t z r)
    htest hB hu ((hP.2.2 _ hfixed).mono_left hsmall)
  simpa only [mul_comm] using hl

/-- The pairing tends to the signed parametrix at its later endpoint. Its
smoothness is used, but no sign or approximate-identity assumption on it is
needed for this endpoint. -/
theorem fixedPole_pairing_tendsto_terminal
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {u : ℝ → M → ℝ} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hu : ContinuousOn (Function.uncurry u) (Ioc s b ×ˢ univ))
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    Tendsto (fun r => ∫ z, K x t z r * u r z ∂sliceVolume g r)
      (𝓝[Ioo s t] t) (𝓝 (u t x)) := by
  have htest : ContinuousOn (fun q : ℝ × M => u q.1 q.2) (Ioc s b ×ˢ univ) :=
    hu
  have hfixed : Continuous (fun z => u t z) :=
    htest.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨hst, htb⟩, mem_univ z⟩)
  have hu : ∀ᶠ r in 𝓝[Ioo s t] t, Integrable (fun z => K x t z r) (sliceVolume g r) ∧
      (∫ z, |K x t z r| ∂sliceVolume g r) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have har : a ≤ r := has.trans hr.1.le
    refine ⟨?_, ?_⟩
    · simpa only [mul_one] using hK.integrableEarlier r t har hr.2 htb x (fun _ => 1)
        continuous_const
    · have he : (fun z => |K x t z r|) = fun z => K x t z r := by
        funext z
        exact abs_of_pos (hK.positive r t har hr.2 htb x z)
      rw [he, hK.mass r t har hr.2 htb x]
  apply tendsto_integral_signed_density_mul_of_continuousOn
    (show t ∈ Ioc s b from ⟨hst, htb⟩)
    (nhdsWithin_mono t (show Ioo s t ⊆ Ioc s b from fun r hr => ⟨hr.1, hr.2.le.trans htb⟩))
    (fun r => sliceVolume g r) (fun r z => K x t z r) (fun r z => u r z)
    htest (by norm_num : (0 : ℝ) ≤ 1) hu
  exact (hK.weakEarlier t ⟨has.trans_lt hst, htb⟩ x _ hfixed).mono_left
    (nhdsWithin_mono t (fun r hr => ⟨has.trans hr.1.le, hr.2⟩))

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
