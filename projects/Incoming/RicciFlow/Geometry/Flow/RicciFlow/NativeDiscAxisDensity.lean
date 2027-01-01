/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.SNCDistinctPrimeDensity
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscHeatFamily

/-! # Integrability in the actual reduced divisor coordinates -/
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

open FCapacityDistinctPrimeDensity (admissibleExponent exceptional closedPolydisc localNorms)
open FCapacityDistinctPrimeDensity.Proof
local notation "sncWeight" => FCapacityDistinctPrimeDensity.density

/-- Integrate the original factors in centered coordinates for every
admissible exponent, including charts with no active divisor. -/
def nativeDiscAxisDensityContract : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] {ι : Type*} [Fintype ι]
    (r : Y → ι → ℝ) (α : ι → ℝ) (b : Y → ℝ), (∀ i, Continuous fun y => r y i) →
    Continuous b → (∀ y, 0 < b y) → ∀ q : ℝ, admissibleExponent α q →
    ∀ (n : ℕ) (p : Y) (χ : OpenPartialHomeomorph Y (Model (n + 2))),
    p ∈ χ.source → χ p = 0 → ∀ (I : Finset ι) (j : ι → Fin (n + 2)),
    Set.InjOn j (I : Set ι) → nativeDiscAxisGerms r p χ I j →
    let F := sncWeight (fun i y => r y i) α b
    let D := exceptional (fun i y => r y i)
    let ψ := fun z : Fin (n + 2) → ℂ => χ.symm (WithLp.toLp 2 z)
    ∃ R : ℝ, 0 < R ∧
      let K := closedPolydisc (n + 2) R
      K ⊆ WithLp.toLp 2 ⁻¹' χ.target ∧
      volume.restrict K (ψ ⁻¹' D) = 0 ∧ MemLp (F ∘ ψ) (ENNReal.ofReal q) (volume.restrict K)

private theorem actual_axis_units {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    [Finite ι] [DecidableEq ι] (r : Y → ι → ℝ) (hr : ∀ i, Continuous fun y => r y i)
    (n : ℕ) (p : Y) (χ : OpenPartialHomeomorph Y (Model (n + 2)))
    (hp : p ∈ χ.source) (h0 : χ p = 0) (I : Finset ι) (j : ι → Fin (n + 2))
    (hj : Set.InjOn j (I : Set ι)) (hg : nativeDiscAxisGerms r p χ I j) :
    let ψ := fun z : Fin (n + 2) → ℂ => χ.symm (WithLp.toLp 2 z)
    ∃ (κ : {i // i ∈ I} ↪ Fin (n + 2)) (u : ι → (Fin (n + 2) → ℂ) → ℝ)
      (R : ℝ), 0 < R ∧
      let K := closedPolydisc (n + 2) R
      K ⊆ WithLp.toLp 2 ⁻¹' χ.target ∧
      (∀ i, ContinuousOn (u i) K) ∧ (∀ i, ∀ z ∈ K, 0 < u i z) ∧
      ∀ z ∈ K, ∀ i, r (ψ z) i = localNorms (n + 2) I κ u i z := by
  intro ψ
  let κ : {i // i ∈ I} ↪ Fin (n + 2) :=
    ⟨fun i => j i, fun a b h => Subtype.ext (hj a.property b.property h)⟩
  let L : (Fin (n + 2) → ℂ) → Model (n + 2) := WithLp.toLp 2
  have hL : Continuous L := PiLp.continuous_toLp 2 _
  have ht : L 0 ∈ χ.target := by
    change (0 : Model (n + 2)) ∈ χ.target
    rw [← h0]
    exact χ.map_source hp
  have hn := hL.continuousAt.eventually (χ.open_target.mem_nhds ht)
  have he (i : ι) : ∃ u : (Fin (n + 2) → ℂ) → ℝ, ∀ᶠ z in 𝓝 0,
      ContinuousAt u z ∧ 0 < u z ∧
        r (ψ z) i = if hi : i ∈ I then u z * Complex.normSq (z (κ ⟨i, hi⟩)) else u z := by
    by_cases hi : i ∈ I
    · obtain ⟨v, hv, hv'⟩ := hg.2 i hi
      have hs : Tendsto L (𝓝 0) (𝓝 0) := hL.continuousAt
      have hpos := hv'.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds hv)
      refine ⟨v ∘ L, ?_⟩
      filter_upwards [hs.eventually hv', hs.eventually hpos] with z hz hz'
      refine ⟨hz.1.continuousAt.comp hL.continuousAt, hz', ?_⟩
      rw [dite_eq_left hi, Complex.normSq_eq_norm_sq]
      exact hz.2
    have hc (z) (hz : L z ∈ χ.target) : ContinuousAt (fun w => r (ψ w) i) z :=
      (hr i).continuousAt.comp ((χ.continuousAt_symm hz).comp hL.continuousAt)
    have hψ : ψ 0 = p := by
      change χ.symm 0 = p
      rw [← h0, χ.left_inv hp]
    have hv : 0 < r (ψ 0) i := hψ.symm ▸ hg.1 i hi
    refine ⟨fun z => r (ψ z) i, ?_⟩
    filter_upwards [hn, (hc 0 ht).eventually (lt_mem_nhds hv)] with z hz hv'
    exact ⟨hc z hz, hv', by rw [dite_eq_right hi]⟩
  choose u hu using he
  obtain ⟨O, ho, hO, hmem⟩ := mem_nhds_iff.mp (hn.and (eventually_all.mpr hu))
  obtain ⟨R, hR, hK⟩ := exists_closedPolydisc_subset hO hmem
  refine ⟨κ, u, R, hR, fun _ hz => (ho (hK hz)).1, ?_, ?_, ?_⟩
  · exact fun i _ hz => ((ho (hK hz)).2 i).1.continuousWithinAt
  · exact fun i _ hz => ((ho (hK hz)).2 i).2.1
  exact fun _ hz i => ((ho (hK hz)).2 i).2.2

/-- The square of each actual coordinate norm contributes precisely
one complex radial power. The exceptional set is null for this same chart. -/
theorem native_disc_axis_density : nativeDiscAxisDensityContract := by
  classical
  intro Y _ ι _ r α b hr hb hbp q hq n p χ hp h0 I j hj hg F D ψ
  obtain ⟨κ, u, R, hR, hK, hu, hup, he⟩ :=
    actual_axis_units r hr n p χ hp h0 I j hj hg
  let K := closedPolydisc (n + 2) R
  let rl := localNorms (n + 2) I κ u
  have hc : ContinuousOn ψ K :=
    χ.continuousOn_symm.comp (PiLp.continuous_toLp 2 _).continuousOn hK
  have hd := localDensityConclusions I κ α u (b ∘ ψ) (fun _ => 1)
    FCapacityDistinctPrimeDensity.Consumers.ε R q hR hq hu hup (hb.comp_continuousOn hc)
    continuousOn_const (fun _ _ => hbp _) (fun _ _ => one_pos)
    consumer_epsilon_pos consumer_epsilon_antitone consumer_epsilon_tendsto
  obtain ⟨hz, _, _, _, _, hLp, _⟩ := hd
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul] at hz hLp
  have ha := ae_restrict_mem (μ := volume) (isCompact_closedPolydisc (n + 2) R).measurableSet
  refine ⟨R, hR, hK, ?_, ?_⟩
  · have hset : ψ ⁻¹' D =ᵐ[volume.restrict K] exceptional rl := by
      filter_upwards [ha] with z hz'
      apply propext
      change (∃ i, r (ψ z) i = 0) ↔ ∃ i, rl i z = 0
      exact exists_congr fun i => iff_of_eq (congrArg (· = 0) (he z hz' i))
    exact (measure_congr hset).trans hz
  refine MemLp.ae_eq ?_ hLp
  filter_upwards [ha] with z hz'
  exact (density_congr_at (fun i y => r y i) rl α b (b ∘ ψ) (ψ z) z (he z hz') rfl).symm

end DifferentialGeometry.PDE.RicciFlow
end
