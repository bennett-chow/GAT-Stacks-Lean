/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu curve application.
-/
import CurveScalarInputs
import CurveRatio

/-! # A single reference measure from local scalar germs on a compact manifold

For each proper time use that slice as its own reference metric. The chart
law fixes every germ of the inverse-weighted measure independently of time.
The curvature equation is used separately to identify the slope.
-/

noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck.CurveInput
attribute [local instance] ComplexManifold.realIsManifold

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [CompactSpace V]
local notation "II" => 𝓘(ℝ, F)
local notation "J" => canonicalRealTangentJ (E := F) (M := V)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] in
private theorem common_germs (μ ν : Measure V)
    (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
    (h : ∀ v : V, ∃ D : F → ℝ, HasVolumeGerm μ E v D ∧ HasVolumeGerm ν E v D) :
    μ = ν := by
  apply measure_of_chart_germs (F := F) μ ν
  intro v
  obtain ⟨D, ⟨s, hs, vs, es⟩, ⟨t, ht, vt, et⟩⟩ := h v
  refine ⟨s ∩ t, hs.inter ht, ⟨vs, vt⟩, ?_⟩
  have a := congrArg (fun ρ : Measure F => ρ.restrict (s ∩ t)) es
  have b := congrArg (fun ρ : Measure F => ρ.restrict (s ∩ t)) et
  have ls : s ∩ t ⊆ s := inter_subset_left
  have lt : s ∩ t ⊆ t := inter_subset_right
  simp only [Measure.restrict_restrict_of_subset ls] at a
  simp only [Measure.restrict_restrict_of_subset lt] at b
  exact a.trans b.symm

/-- The given scalar equation yields the measure and slope for the same family. -/
theorem curve_scalar (F V : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V] [CompactSpace V] : CurveScalar F V := by
  unfold CurveScalar
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  intro T hT E χ' P φ g hφ data
  let u := fun t v => deriv (fun s => φ s v) t
  let R := fun t v => Real.exp (-(u t v / 2))
  let μ := fun t => adaptedVolume (g t) (R t)
  have cont (t) (ht : t ∈ Ioo 0 T) : Continuous (R t) := by
    have hu : Continuous (u t) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ) ∞
          (fun a : ℝ × V => φ a.1 a.2) (t, v) :=
        hφ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ v⟩)
      exact (Pro.MovingMass.contMDiffAt_time_deriv hf).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)
    exact Real.continuous_exp.comp (hu.div_const 2).neg
  have germ (t) (ht : t ∈ Ioo 0 T) (v : V) :
      HasVolumeGerm (μ t) E v (Real.exp ∘ P v) := by
    obtain ⟨s, hsub, ho, hv⟩ := mem_nhds_iff.mp ((data v).2.2 t ht)
    refine ⟨s, ho, hv, ?_⟩
    dsimp only [μ]
    rw [map_adapted_density E (g t) (cont t ht) v,
      restrict_withDensity ho.measurableSet, restrict_withDensity ho.measurableSet]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    apply congrArg ENNReal.ofReal
    rw [show adaptedDensity E (g t) (R t) v z =
          R t ((chartAt F v).symm z) * adaptedDensity E (g t) (fun _ => 1) v z by
        simp [adaptedDensity], hsub hz]
    dsimp only [R, u, Function.comp_apply]
    rw [← Real.exp_add, add_comm, add_neg_cancel_right]
  have eq (ν : Measure V) (hν : ∀ v, HasVolumeGerm ν E v (Real.exp ∘ P v))
      (t) (ht : t ∈ Ioo 0 T) : ν = μ t :=
    common_germs ν (μ t) E fun v => ⟨_, hν v, germ t ht v⟩
  have mid : T / 2 ∈ Ioo 0 T := ⟨half_pos hT, half_lt_self hT⟩
  refine ⟨⟨μ _, germ _ mid, fun ν hν => eq ν hν _ mid⟩, ?_⟩
  intro ν hν
  refine ⟨fun v => ⟨P v, (data v).1, hν v, (data v).2.1⟩, ?_⟩
  intro t ht
  rw [eq ν hν t ht]
  apply measure_of_speed (g t) (g t) (R t) (u t) (cont t ht) (fun _ => Real.exp_pos _)
  intro v
  dsimp only [R]
  rw [riemannianVolumeDensity_self, one_div, Real.log_inv, Real.log_exp]
  ring

/-- The two ambient corrections preserve the given metric while normalizing
the slope and the measure for the curve consumer. -/
theorem curve_gauge {T : ℝ} {A B A' χ' : Form F V 2}
    (E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F)
    (a b : C^∞⟮II, V; ℝ⟯) (ν : Measure V)
    (φ : ℝ → C^∞⟮II, V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II V)
    (hA : A = A' + manifoldDdc J a a.contMDiff)
    (hc : T⁻¹ • (B - A) = χ' + manifoldDdc J b b.contMDiff)
    (hν : DensitySlope ν E χ')
    (hφ : ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun a : ℝ × V => φ a.1 a.2) (Ioo 0 T ×ˢ univ))
    (hg : ∀ t ∈ Ioo 0 T, CanonicalKahler.Hermitian (g t) ∧
      canonicalFundamentalForm (g t) =
        A' + t • χ' + manifoldDdc J (φ t) (φ t).contMDiff)
    (hv : ∀ t ∈ Ioo 0 T, kahlerVolume (g t) = ν.withDensity
      (fun y => ENNReal.ofReal (Real.exp (deriv (fun s => φ s y) t / 2)))) :
    DensitySlope (gaugeVolume ν b) E (T⁻¹ • (B - A)) ∧
      CurveSolution T A B (gaugeVolume ν b) (gaugePotential a b φ) g := by
  refine ⟨measure_slope b hc hν, gauge_smooth a b φ hφ, ?_, ?_⟩
  · intro t ht
    have aff : (1 - t / T) • A + (t / T) • B = A + t • (T⁻¹ • (B - A)) := by
      rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
      abel
    rw [aff]
    exact ⟨(hg t ht).1, gauge_metric a b φ (g t) t hA hc (hg t ht).2⟩
  exact fun t ht => (hv t ht).trans (gauge_speed a b φ ht hφ ν)

end MMPCheck.CurveInput
end
