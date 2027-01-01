/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCutoffEnergy
import OriginalDiscTwoMaximaSources

/-! # Interior bounds from paired scalar evolution inequalities -/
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

open FCapacityCanonicalApproximation

/-- Paired scalar estimates on each larger compact subset give
an interior bound after any delay, independent of the last proper clock. -/
def nativeDiscInteriorEnergyContract : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (Ω : Set X) (s T : ℝ) (Y V : ℝ → X → ℝ),
    let W := Ico s T ×ˢ Ω
    IsOpen Ω → ContinuousOn (Function.uncurry Y) W → ContinuousOn (Function.uncurry V) W →
    (∀ L : Set X, IsCompact L → L ⊆ Ω → ∃ R C a c : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ 0 < a ∧ 0 < c ∧
      ∀ t ∈ Ico s T, ∀ z ∈ L, 0 ≤ V t z ∧ a * V t z ≤ 1 / 2 ∧
      (s < t → 0 < Y t z →
        ContDiffAt ℝ ∞ (Y t) z ∧ ContDiffAt ℝ ∞ (V t) z ∧
        ∃ (g : X →L[ℝ] X →L[ℝ] ℝ) (e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
          (p q J : ℝ),
          (∀ u, ‖u‖ ^ 2 ≤ R * g u u ∧ g u u ≤ R * ‖u‖ ^ 2) ∧
          Matrix.of (fun i j => g (e i) (e j)) = 1 ∧
          HasDerivAt (fun r => Y r z) p t ∧ HasDerivAt (fun r => V r z) q t ∧
          (∑ i, (fderiv ℝ (Y t) z (e i)) ^ 2) ≤ 4 * Y t z * J ∧
          p + nativeMetricTrace e z (Y t) ≤ C * (1 + Y t z) + a * c / 2 * (Y t z) ^ 2 - J ∧
          q + nativeMetricTrace e z (V t) ≤ C - c * Y t z)) →
    ∀ K : Set X, IsCompact K → K ⊆ Ω → ∀ σ ∈ Ioo s T, ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico σ T, ∀ z ∈ K, Y t z ≤ B

/-- Localize strictly inside the open set. Choose all constants
before bounding any one of the proper cylinders ending at b. -/
theorem native_disc_interior_energy : nativeDiscInteriorEnergyContract := by
  intro X _ _ _ Ω s T Y V W ho hY hV hpair K hK hsub σ hσ
  obtain ⟨O, hO, hKO, hL, hcompact⟩ :=
    exists_open_between_and_isCompact_closure hK ho hsub
  obtain ⟨ψ, hψ, _, hsup, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hO hK.isClosed hKO
  obtain ⟨R, C, a, c, hR, hc, ha, hd, hrate⟩ := hpair _ hcompact hL
  have hst := hσ.1.trans hσ.2
  obtain ⟨N, hn, hcost⟩ := native_disc_cutoff_cost (Tensor.Coordinates.chartModelBasis X)
    _ ψ R (T - s) hcompact (fun y _ => hψ.contDiffAt) hR (sub_nonneg.mpr hst.le)
  have hn' := zero_lt_one.trans_le hn
  let D := C + N ^ 2 * C + 2 * N ^ 2 + 16 * N
  have hCD : C ≤ D := by unfold D; linarith [show 0 ≤ N ^ 2 * C by positivity, sq_nonneg N]
  have hD := hc.trans hCD
  let H := N ^ 2
  have hH : 0 < H := by unfold H; positivity
  let B := 2 * H + (2 * D + a * (2 * H) * D) / (a * c / 2)
  have hB : 0 ≤ B := by unfold B; positivity
  let ρ := fun (r : ℝ) (z : X) => (r - s) * ψ z
  let U := fun r z => (ρ r z) ^ 2 * Y r z
  have hpos (t z) (h : 0 < U t z) : 0 < Y t z :=
    pos_of_mul_pos_right h (sq_nonneg _)
  have hdelay := sub_pos.mpr hσ.1
  refine ⟨B / (σ - s) ^ 2, by positivity, ?_⟩
  intro b hb x hx
  have hs := hσ.1.trans_le hb.1
  have hclip : Icc s b ⊆ Ico s T := fun _ h => ⟨h.1, h.2.trans_lt hb.2⟩
  have hw : Icc s b ×ˢ closure O ⊆ W := Set.prod_mono hclip hL
  have hρ : ContinuousOn (Function.uncurry ρ) (Icc s b ×ˢ closure O) :=
    (continuousOn_fst.sub continuousOn_const).mul (hψ.continuous.comp continuous_snd).continuousOn
  have hU : ContinuousOn (Function.uncurry U) (Icc s b ×ˢ closure O) :=
    (hρ.pow 2).mul (hY.mono hw)
  have hv (t) (ht : t ∈ Icc s b) (z) (hz : z ∈ closure O) :
      0 ≤ V t z ∧ a * V t z ≤ 1 / 2 :=
    ⟨(hrate t (hclip ht) z hz).1, (hrate t (hclip ht) z hz).2.1⟩
  have hi (t) (ht : t ∈ Icc s b) (z) (hz : z ∈ closure O) (hp : 0 < U t z) :
      s < t ∧ closure O ∈ 𝓝 z ∧ U t z ≤ H * Y t z := by
    have hy := hpos t z hp
    have hne : ρ t z ≠ 0 := fun he => by simp [U, he] at hp
    have hst' := lt_of_le_of_ne ht.1 (by rintro rfl; simp [ρ] at hne)
    have hm : z ∈ O := hsup ▸ (show z ∈ Function.support ψ from right_ne_zero_of_mul hne)
    obtain ⟨_, _, g, _, _, _, _, hell, _⟩ := (hrate t (hclip ht) z hz).2.2 hst' hy
    have hr := (hcost s t ht.1 (sub_le_sub_right (hclip ht).2.le s) z hz g hell).2.1
    exact ⟨hst', mem_of_superset (hO.mem_nhds hm) subset_closure,
      mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hr.trans (le_abs_self _))) hy.le⟩
  have htop : U b x ≤ B := by
    refine native_disc_bernstein_rates _ s b H D a c U V Y hcompact hH hD ha hd
      hU (hV.mono hw) hv hi ?_ b (right_mem_Icc.mpr hs.le) x (subset_closure (hKO hx))
    intro t ht z hz hp hst'
    have hy := hpos t z hp
    obtain ⟨h₁, h₂, g, e, p, q, J, hell, he, dp, dq, hg, hu, hq⟩ :=
      (hrate t (hclip ht) z hz).2.2 hst' hy
    obtain ⟨hr, hrb, _, _, hf⟩ :=
      hcost s t ht.1 (sub_le_sub_right (hclip ht).2.le s) z hz g hell
    obtain ⟨hj, k, dk, hk⟩ := hf e he
    obtain ⟨h₃, d, dd, h₄⟩ := native_disc_cutoff_energy e z ρ Y t k p N C (a * c / 2) J
      hn hc hy hr h₁ dk dp hrb hk hj hg hu
    exact ⟨h₃, h₂, e, d, q, dd, dq, h₄, hq.trans (sub_le_sub hCD le_rfl)⟩
  have ht : (b - s) ^ 2 * Y b x ≤ B := by
    simpa only [U, ρ, (hone x).mp hx, mul_one] using htop
  by_cases hy : 0 ≤ Y b x
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdelay.le
      (sub_le_sub_right hb.1 s) 2) hy).trans ht
  exact (not_le.mp hy).le.trans (by positivity)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_interior_energy))

end DifferentialGeometry.PDE.RicciFlow
end
