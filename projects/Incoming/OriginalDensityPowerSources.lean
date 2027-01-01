/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDensityPower
import OriginalBandWidthSources

/-! # Terminal volume against the resolution background -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open UniformSpace

/-- Use the original density at one proper clock. The reference measure
on W is the pullback under the same embedding into the resolution. -/
def nativeTerminalDominationContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (a T B : ℝ) (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W),
    let μ := riemannianVolumeMeasure II M (S.family.metric a)
    a < T → 0 ≤ B → Ico a T ⊆ D.regular →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
    IsFiniteMeasure μ → nativeTerminalMetricLimit S T W h →
    ∀ {R : Type*} [MeasurableSpace R] (j : M → R) (η : Measure R) [IsFiniteMeasure η]
      (p q : ℝ) (H : R → ℝ), MeasurableEmbedding j → p.HolderConjugate q →
      (∀ x, 0 ≤ H x) → MemLp H (ENNReal.ofReal p) η →
      Measure.map j μ = η.withDensity (fun x => ENNReal.ofReal (H x)) →
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen II W.isOpen)
      let ν := riemannianVolumeMeasure II W h
      let ρ := η.comap (fun x : W => j x)
      IsFiniteMeasure ρ ∧ IsFiniteMeasure ν ∧ 0 < 1 / q ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Set W, MeasurableSet B → ν.real B ≤ C * ρ.real B ^ (1 / q)

open private regular_volume_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCommonNets

/-- A single proper volume controls all later metrics and their compact
limit. Compare only measurable images of the given inclusion. -/
theorem native_terminal_domination {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeTerminalDominationContract S := by
  intro hS a T B W h μ ha hB hr hR hf hm R _ j η _ p q H hj hpq hH hi hmap σ ν ρ
  let V := fun t => riemannianVolumeMeasure II W ((S.family.metric t).restrictOpen W)
  let c := ENNReal.ofReal (Real.exp (B * (T - a)))
  have hv : MeasurableEmbedding (Subtype.val : W → M) := W.isOpenEmbedding'.measurableEmbedding
  have hvf : IsFiniteMeasure (V a) := by
    have hx := hv.map_apply (V a) univ
    rw [preimage_univ, map_riemannianVolumeMeasure_restrictOpen (S.family.metric a) W] at hx
    exact ⟨hx ▸ measure_lt_top _ _⟩
  let Ω := c • V a
  have hΩ : IsFiniteMeasure Ω := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hdom : ∀ t ∈ Ioo a T, V t ≤ Ω := by
    intro t ht
    have hle := Measure.restrict_mono_measure (regular_volume_bound S hS hB hr hR ht) (W : Set M)
    rw [Measure.restrict_smul, ← map_riemannianVolumeMeasure_restrictOpen (S.family.metric t) W,
      ← map_riemannianVolumeMeasure_restrictOpen (S.family.metric a) W] at hle
    apply Measure.le_iff.mpr
    intro s _
    have he := hle (Subtype.val '' s)
    rw [Measure.smul_apply, hv.map_apply, hv.map_apply, hv.injective.preimage_image] at he
    exact he
  obtain ⟨seq, hseq⟩ := Filter.exists_seq_tendsto (𝓝[<] T)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually (Ioo_mem_nhdsLT ha))
  let t (n : ℕ) := seq (n + N)
  have ht (n : ℕ) : t n ∈ Ioo a T := hN _ (Nat.le_add_left N n)
  have hu : Tendsto t atTop (𝓝[<] T) := hseq.comp (tendsto_add_atTop_nat N)
  let g := fun i => (S.family.metric (t i)).restrictOpen W
  have hc (K : Set W) (hK : IsCompact K) : MetricCPConvergenceOn K 0 g h h := by
    intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hu.eventually (hm K hK (ε / 2) (half_pos hε)))
    refine ⟨k, fun i hi => lt_of_le_of_lt
      (metricDerivNormSupOn_le_of_forall K 0 (g i) h h (ε / 2) (half_pos hε).le ?_)
      (half_lt_self hε)⟩
    intro a ha x hx
    obtain rfl := Nat.eq_zero_of_le_zero ha
    exact hk i hi x hx
  have hd (n : ℕ) : riemannianVolumeMeasure II W (g n) ≤ Ω := hdom _ (ht n)
  have hν : ν ≤ Ω := Geometry.Measure.volume_measure_le_of_compact_c0_limit g h h hc Ω hd
  let i := fun x : W => j x
  have hi' : MeasurableEmbedding i := hj.comp hv
  have he (s) (hs : MeasurableSet s) : ρ s = η (i '' s) :=
    Measure.comap_apply i hi'.injective (fun _ => hi'.measurableSet_image.mpr) η hs
  have hρ : IsFiniteMeasure ρ := ⟨by rw [he _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  obtain ⟨C, hC, hevent⟩ := native_density_power η p q H hpq hH hi
  refine ⟨hρ, isFiniteMeasure_of_le Ω hν, one_div_pos.mpr hpq.right_pos,
    Real.exp (B * (T - a)) * C, by positivity, ?_⟩
  intro s hs
  have hm' := hevent (i '' s) (hi'.measurableSet_image.mpr hs)
  rw [← hmap, measureReal_def, show i '' s = j '' (Subtype.val '' s) from
    Set.image_comp j Subtype.val s, hj.map_apply, hj.injective.preimage_image] at hm'
  have hv' : V a s ≤ μ (Subtype.val '' s) := by
    have hle := (Measure.restrict_le_self (μ := μ) (s := (W : Set M))) (Subtype.val '' s)
    unfold μ at hle
    rw [← map_riemannianVolumeMeasure_restrictOpen (S.family.metric a) W, hv.map_apply,
      hv.injective.preimage_image] at hle
    exact hle
  have hvs := (ENNReal.toReal_mono (measure_ne_top _ _) hv').trans hm'
  have ht' := ENNReal.toReal_mono (measure_ne_top Ω s) (hν s)
  unfold Ω c at ht'
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at ht'
  rw [measureReal_def ρ, he s hs, show i '' s = j '' (Subtype.val '' s) from
    Set.image_comp j Subtype.val s, mul_assoc]
  exact ht'.trans (mul_le_mul_of_nonneg_left hvs (Real.exp_pos _).le)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_terminal_domination))

end DifferentialGeometry.PDE.RicciFlow
end
