/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscTouchLap
import OriginalDiscFlatTraceSources
import DifferentialGeometry.Geometry.Operator.Laplacian.Comparison
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Local Schwarz estimate for the actual logarithmic trace -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A logarithmic lift and a physical trace germ at each clock
suffice for the Schwarz inequality on the original moving manifold. -/
def nativeDiscChartSchwarzContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a b : ℝ, a < b → Ioo a b ⊆ D.regular →
    (∀ t ∈ Ioo a b, CanonicalKahlerPotential.IsKahler (S.family.metric t)) →
    ∀ {β : Type*} [Fintype β] (c : OpenPartialHomeomorph M E) (p : M)
      (Z : E → β → ℂ) (L : M → ℝ) (Q : ℝ → M → ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M → p ∈ c.source →
      (∃ i, Z (c p) i ≠ 0) → (∀ᶠ x in 𝓝 (c p), ContDiffAt ℂ ∞ Z x) →
      ContMDiff II 𝓘(ℝ) ∞ L →
      (L ∘ c.symm =ᶠ[𝓝 (c p)] fun y => Real.log (∑ i, ‖Z y i‖ ^ 2)) →
      let g := S.family.metric
      let Δ := fun t => laplacian (LeviCivita (g t)) (g t)
      let U := fun t y => Real.log (1 + Q t y)
      (∀ t ∈ Ioo a b, ∀ᶠ y in 𝓝 p, 4 * Q t y = Δ t L y) →
      ∀ t ∈ Ioo a b, 0 ≤ Q t p ∧ ContMDiffAt II 𝓘(ℝ) ∞ (U t) p ∧
        deriv (fun r => U r p) t - Δ t (U t) p ≤ 8 * Q t p

open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover

/-- Use one fixed comparison for the time derivative and the
squared spatial contact estimate on the same open. -/
theorem native_disc_chart_schwarz {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscChartSchwarzContract S := by
  intro hS a b hab hreg hk β _ c p Z L Q hc hp hn hd hL hZ g Δ U hQ
  obtain ⟨V, hpV, f, hf, hzero, hu, htr⟩ :=
    native_disc_chart_trace c p Z L hc hp hn hd hL hZ
  let x : V := ⟨p, hpV⟩
  let d := fun y => 1 + ‖f y‖ ^ 2
  let u := Real.log ∘ d
  let G := fun t => (g t).restrictOpen V
  let : InnerProductSpace ℝ (EuclideanSpace ℂ β) := InnerProductSpace.complexToReal
  let H := euclideanMetric (E := EuclideanSpace ℂ β)
  let e := fun t => CurvedMapEnergy.energy (G t) H f
  let A := fun t y => Real.log (1 + e t y)
  let v := L ∘ (Subtype.val : V → M)
  let δ := fun t => laplacian (LeviCivita (G t)) (G t)
  have h₂ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hv (r) (y : V) : δ r v y = Δ r L y.val :=
    laplacian_restrictOpen_of_contMDiffAt (g r) V (x := y) ((hL y.val).of_le h₂)
  have htrace (r) (hr : r ∈ Ioo a b) :=
    htr (G r) (kahler_open _ (hk r hr) V)
  have heq (r) (hr : r ∈ Ioo a b) : Q r p = e r x := by
    apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    exact (hQ r hr).self_of_nhds.trans ((hv r x).symm.trans (htrace r hr).2)
  intro t ht
  have hpos : 0 ≤ Q t p := (heq t ht).symm ▸ CurvedMapEnergy.energy_nonneg (G t) H f x
  have hqt : ContMDiffAt II 𝓘(ℝ) ∞ (Q t) p := by
    have hd' : ContMDiff II 𝓘(ℝ) ∞ (fun y => (1 / 4 : ℝ) * Δ t L y) :=
      contMDiff_const.mul (contMDiff_laplacian_leviCivita (g t) hL)
    apply (hd' p).congr_of_eventuallyEq
    filter_upwards [hQ t ht] with y hy
    linarith only [hy]
  have hU : ContMDiffAt II 𝓘(ℝ) ∞ (U t) p :=
    (Real.contDiffAt_log.mpr (add_pos_of_pos_of_nonneg one_pos hpos).ne').contMDiffAt.comp p
      (contMDiffAt_const.add hqt)
  refine ⟨hpos, hU, ?_⟩
  have hA : ContMDiff II 𝓘(ℝ) ∞ (A t) :=
    CurvedMapEnergy.log_energy_contMDiff (G t) H f
      (SchwarzPotential.contMDiff_real_of_complex hf)
  have h₀ : d x = 1 := by simp only [d, show f x = 0 from hzero, norm_zero, zero_pow
    (by decide : 2 ≠ 0), add_zero]
  have hbound : ∀ᶠ y in 𝓝 x, 1 ≤ d y ∧ 0 ≤ e t y ∧ e t y ≤ d y ^ 2 * Q t y.val := by
    filter_upwards [(continuous_subtype_val.tendsto x) (hQ t ht)] with y hy
    refine ⟨le_add_of_nonneg_right (sq_nonneg _), CurvedMapEnergy.energy_nonneg (G t) H f y, ?_⟩
    have hb : 4 * e t y ≤ d y ^ 2 * δ t v y := ((htrace t ht).1 y).2
    rw [hv, ← show 4 * Q t y.val = Δ t L y.val from hy] at hb
    linarith only [hb]
  have hsp : δ t (A t) x - 2 * δ t u x ≤ δ t (fun y => U t y.val) x :=
    native_disc_touch_lap (G t) x d (e t) (fun y => Q t y.val) (hu x) (hA x)
      (hU.comp x (contMDiff_subtype_val x)) h₀ (heq t ht) hbound
  have hu' : δ t u x = 4 * Q t p :=
    ((htrace t ht).1 x).1.symm.trans ((hv t x).trans (hQ t ht).self_of_nhds.symm)
  have hU' : δ t (fun y => U t y.val) x = Δ t (U t) p :=
    laplacian_restrictOpen_of_contMDiffAt (g t) V (x := x) (hU.of_le h₂)
  have he : (fun r => U r p) =ᶠ[𝓝 t] (fun r => A r x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact congrArg (fun z => Real.log (1 + z)) (heq r hr)
  have hheat : deriv (fun r => A r x) t - δ t (A t) x ≤ 0 :=
    (native_disc_flat_evolution S hS a b hab hreg hk V f hf).2 t ht x
  rw [he.deriv_eq]
  linarith only [hheat, hsp, hu', hU']

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_chart_schwarz))

end DifferentialGeometry.PDE.RicciFlow
end
