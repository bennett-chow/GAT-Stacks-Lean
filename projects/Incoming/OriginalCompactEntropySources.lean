/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactEntropy
import OriginalEntropyRateSources

/-! # Entropy increments on the actual row -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

/-- Both endpoint entropies use the same physical probability row.
Neither a uniform upper bound on shrinking windows nor a lower bound
on the density is required to pass to the limit on a proper window. -/
def nativePhysicalEntropyContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B K d : ℝ), Ioo a T ⊆ D.regular → 0 ≤ B →
    (∀ t ∈ Ico a T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    ∀ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc),
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    nativeFixedPoleHeat a T ν P → (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    nativeFisherFamily S a T B K d ρ →
    let H := fun t => ∫ x, Real.log (ρ t x) ∂ν t
    let F := fun t => ∫ x, normGradSqFun (g t) (fun y => Real.log (ρ t y)) x ∂ν t
    let R := fun t => ∫ x, S.scalar t x ∂ν t
    ∀ s b : ℝ, a < s → s < b → b < T →
      IntegrableOn F (Ioc s b) ∧ IntegrableOn R (Ioc s b) ∧
      H b - H s = ∫ t in Ioc s b, F t + R t

open private entropy_limit cutH from RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- The exact increment on the measured row, including both endpoint traces. -/
theorem native_physical_entropy {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativePhysicalEntropyContract S := by
  intro hS a T B K d hu hB hl g μ P k ρ hg ν hν he hρ H F R s b ha hs hb
  have hsub : Icc s b ⊆ Ioo a T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨_, hm, hfi, _⟩ := native_fisher_action S a T B K d ρ hρ k he s b ha hs hb
  obtain ⟨hir, _, _, hmon, _⟩ :=
    native_row_entropy_increment S hS a T B ν P hν hB hl hg s b ha.le hs hb
  have hri : IntegrableOn R (Ioc s b) :=
    (hmon.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨hfi, hri, ?_⟩
  obtain ⟨hslab, hest⟩ := hρ.2.2 s b ha hs hb
  obtain ⟨_, _, hupp, χ, hc, hn, hx, e, hz, hcut⟩ := hslab
  obtain ⟨C, hC, hrate⟩ := native_row_entropy_rate S hS (K / (T - b) ^ d)
  let J := fun j t => ∫ x, nativeEntropyRate (g t) (ρ t) (χ j) x ∂μ t
  let Y := fun j t => ∫ x, cutH (ρ t) (χ j) x ∂μ t
  have hclock (t) (ht : t ∈ Icc s b) : b - t ∈ Icc 0 (b - s) :=
    ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hend (t) (ht : t ∈ Icc s b) :
      Tendsto (fun j => Y j t) atTop (𝓝 (H t - 1)) := by
    have hh := hest.1 (b - t) (hclock t ht)
    simp only [sub_sub_cancel] at hh
    have hp (x) := (((hρ.2.1 t (hsub ht)).2 x).1.1)
    have heq : H t = ∫ x, ρ t x * Real.log (ρ t x) ∂μ t :=
      (fisher_reweight (μ t) (k t) (he t (hsub ht)) hp _).2
    rw [heq]
    exact entropy_limit (ρ t) hh.1 hh.2.1 (hρ.2.1 t (hsub ht)).1 χ hn hx
  have hr : ∀ᵐ t ∂volume.restrict (Ioc s b),
      Tendsto (fun j => J j t) atTop (𝓝 (F t + R t)) ∧
      ∀ j, |J j t| ≤ 2 * F t + R t + 2 * B + C * e j := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hm] with t ht hi
    have ht' := Ioc_subset_Icc_self ht
    have ht₀ := hsub ht'
    have hht := hupp (b - t) (hclock t ht')
    simp only [sub_sub_cancel] at hht
    refine hrate t (hu ht₀) (k t) (ρ t) B hB (hl t ⟨ht₀.1.le, ht₀.2⟩)
      (he t ht₀) (fun x => ⟨((hρ.2.1 t ht₀).2 x).1.1, (hht.2.2 x).1⟩) hht.2.1
      hi (hir t ht') χ e hc hn hx hz ?_
    intro j
    simpa only [sub_sub_cancel, normGradSqFun_def] using hcut j (b - t) (hclock t ht')
  have hJ (j) : IntegrableOn (J j) (Ioc s b) ∧
      (∫ t in Ioc s b, J j t) = Y j b - Y j s :=
    native_compact_entropy S hS a T B K d ρ hu hρ s b ha hs hb (χ j) (hc j)
  obtain ⟨L, hL⟩ := hz.bddAbove_range
  have hd : IntegrableOn (fun t => 2 * F t + R t + 2 * B + C * L) (Ioc s b) := by
    have : IsFiniteMeasure (volume.restrict (Ioc s b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact (((hfi.const_mul _).add hri).add (integrable_const _)).add (integrable_const _)
  have hlim : Tendsto (fun j => ∫ t in Ioc s b, J j t) atTop
      (𝓝 (∫ t in Ioc s b, F t + R t)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j => (hJ j).1.aestronglyMeasurable)
      hd ?_ (hr.mono fun _ ht => ht.1)
    intro j
    filter_upwards [hr] with t ht
    rw [Real.norm_eq_abs]
    exact (ht.2 j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hL ⟨j, rfl⟩) hC))
  have hlim' := (hend b (right_mem_Icc.mpr hs.le)).sub (hend s (left_mem_Icc.mpr hs.le))
  have hh := tendsto_nhds_unique (hlim.congr (fun j => (hJ j).2)) hlim'
  rw [hh]
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_physical_entropy))

end DifferentialGeometry.PDE.RicciFlow
end
