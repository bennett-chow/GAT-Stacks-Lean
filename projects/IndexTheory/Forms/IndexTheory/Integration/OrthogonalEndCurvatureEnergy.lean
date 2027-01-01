import IndexTheory.Geometry.OrthogonalExteriorEndMetric
import IndexTheory.Integration.FiniteCoverScalar
import IndexTheory.Integration.ExteriorCurvatureEnergy
import IndexTheory.Geometry.CurvatureOpenRestriction

/-! # Curvature energy on the actual orthogonal quotient end -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup E4 := PiLp.normedAddCommGroup 2 (fun _ : Fin 4 => ℝ)
private local instance : InnerProductSpace ℝ E4 := PiLp.innerProductSpace (fun _ : Fin 4 => ℝ)
variable {Γ : Type*} [Group Γ] [Finite Γ]
  (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4))
  (hdet : ∀ a, LinearMap.det (ρ a).toLinearEquiv.toLinearMap = 1)
  (hfree : ∀ a : Γ, ∀ x : sphere (0 : E4) 1, ρ a (x : E4) = x → a = 1)
  (R₀ : ℝ) (hR₀ : 0 ≤ R₀)
  {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
local notation "Ext" => (TopologicalSpace.Opens.mk (Set.preimage (norm : E4 → ℝ) (Ioi R₀)) (isOpen_Ioi.preimage continuous_norm))
variable (g : SmoothRiemannianMetric (𝓡 4) M)
  (p : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4)
    ((orthogonalSphereQuotientManifold ρ hdet hfree).Carrier × ℝ) M ∞)
  (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
local notation "End" => (TopologicalSpace.Opens.mk p.target p.open_target)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace Ext := borel Ext
private local instance : BorelSpace Ext := ⟨rfl⟩
private local instance : MeasurableSpace End := borel End
private local instance : BorelSpace End := ⟨rfl⟩
private local instance : SigmaCompactSpace Ext := isSigmaCompact_iff_sigmaCompactSpace.mp
  (Geometry.isSigmaCompact_of_isOpen (𝓡 4) (Ext).isOpen)
include R₀ hR₀ hsource in
omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
private theorem endSigmaCompact : SigmaCompactSpace End := by
  let q := orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource
  have hq := orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource
  have hs : Function.Surjective q := by
    intro y
    have h := orthogonalExteriorEndCover_encard_fiber ρ hdet hfree R₀ hR₀ p hsource y
    have hn : {x : Ext | q x = y}.Nonempty := Set.encard_pos.mp (by
      rw [h]
      exact_mod_cast (Nat.card_pos (α := Γ)))
    exact hn
  apply isSigmaCompact_univ_iff.mp
  rw [← Set.range_eq_univ.mpr hs]
  exact isSigmaCompact_range hq.contMDiff.continuous

private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- C² decay of the actual lifted metric yields curvature-energy integrability
and a quantitative tail on the same physical end. The sheet count is derived
from the original action, and appears as its exact divisor. -/
theorem exists_end_riemannNormSq_integrable_tail_of_coefficient_decay
    {C τ Rdecay : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ x : Ext, Rdecay ≤ ‖(x : E4)‖ →
      ‖iteratedFDeriv ℝ k (fun y =>
        metricCoefficientsOnOpen Ext (orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p
          (by rw [hsource])) y - (show E4 →L[ℝ] E4 →L[ℝ] ℝ from innerSL ℝ)) x‖ ≤
        C * ‖(x : E4)‖ ^ (-τ - (k : ℝ))) :
    let _ : SigmaCompactSpace End := endSigmaCompact ρ hdet hfree R₀ hR₀ p hsource
    ∃ R₁ D : ℝ, max R₀ Rdecay ≤ R₁ ∧ 1 ≤ R₁ ∧ 0 ≤ D ∧ ∀ R : ℝ, R₁ ≤ R →
      IntegrableOn (riemannNormSq (g.restrictOpen End))
        {y : End | R < (p.symm y.val).2 + R₀}
        (riemannianVolumeMeasure (I := 𝓡 4) (M := End) (g.restrictOpen End)) ∧
      (∫ y : End in {y : End | R < (p.symm y.val).2 + R₀},
        riemannNormSq (g.restrictOpen End) y
          ∂riemannianVolumeMeasure (I := 𝓡 4) (M := End) (g.restrictOpen End)) ≤
        (D / (Nat.card Γ : ℝ)) * R ^ (-2*τ) := by
  let _ : SigmaCompactSpace End := endSigmaCompact ρ hdet hfree R₀ hR₀ p hsource
  let q := orthogonalExteriorEndCover ρ hdet hfree R₀ hR₀ p hsource
  let hq := orthogonalExteriorEndCover_isLocalDiffeomorph ρ hdet hfree R₀ hR₀ p hsource
  let ge := g.restrictOpen End
  let gm := orthogonalExteriorMetric ρ hdet hfree R₀ hR₀ g p (by rw [hsource])
  have hm : gm = localPullMetric ge q hq :=
    orthogonalExteriorMetric_eq_localPullMetric_end ρ hdet hfree R₀ hR₀ g p hsource
  have hc (y : End) : {x : Ext | q x = y}.encard = (Nat.card Γ : ℕ∞) :=
    orthogonalExteriorEndCover_encard_fiber ρ hdet hfree R₀ hR₀ p hsource y
  have hk : 0 < Nat.card Γ := Nat.card_pos
  have hkR : 0 < (Nat.card Γ : ℝ) := by exact_mod_cast hk
  have he : riemannNormSq ge ∘ q = riemannNormSq gm := by
    funext x
    change riemannNormSq ge (q x) = riemannNormSq gm x
    rw [hm]
    exact (normSq0S_metricRm04At_localPullMetric ge q hq x).symm
  obtain ⟨S,D,hS,hS',hD,htail⟩ :=
    exists_riemannNormSq_integrable_tail_of_coefficient_decay Ext gm
      (R₀ := Rdecay) hC hτ hdecay
  refine ⟨max R₀ S,D,max_le_max le_rfl hS,
    hS'.trans (le_max_right _ _),hD,fun R hR => ?_⟩
  let s : Set End := {y | R < (p.symm y.val).2 + R₀}
  have hpcont : Continuous (fun y : End => p.symm y.val) :=
    p.symm.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      (fun y => y.property)
  have hs : MeasurableSet s :=
    (isOpen_lt continuous_const (hpcont.snd.add continuous_const)).measurableSet
  have hpre : q ⁻¹' s = {x : Ext | R < ‖(x : E4)‖} := by
    ext x
    change (R < (p.symm (q x).val).2 + R₀) ↔ R < ‖x.val‖
    rw [orthogonalExteriorEndCover_radius]
  have hf : Measurable (riemannNormSq ge) := (riemannNormSq_contMDiff ge).continuous.measurable
  obtain ⟨hi,hbound⟩ := htail R ((le_max_right _ _).trans hR)
  have hi' : IntegrableOn (riemannNormSq ge ∘ q) (q ⁻¹' s)
      (riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) (localPullMetric ge q hq)) := by
    rw [he,hpre,← hm]
    exact hi
  have hbase := (integrableOn_comp_iff_of_finite_localIsometry ge hq (Nat.card Γ) hk hc hf hs).mp hi'
  refine ⟨hbase,?_⟩
  have hpush := riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    gm ge hq hm.symm (Nat.card Γ) hc
  have hid := setIntegral_map (μ := riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) gm)
    hs hf.stronglyMeasurable.aestronglyMeasurable hq.contMDiff.continuous.measurable.aemeasurable
  rw [hpush,Measure.restrict_smul,integral_smul_measure] at hid
  change (Nat.card Γ : ℝ) * (∫ y in s, riemannNormSq ge y
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := End) ge) =
    ∫ x in q ⁻¹' s, (riemannNormSq ge ∘ q) x
      ∂riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) gm at hid
  rw [he,hpre] at hid
  calc
    _ = ((Nat.card Γ : ℝ) * (∫ y in s, riemannNormSq ge y
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := End) ge)) / (Nat.card Γ : ℝ) := by
      field_simp [hkR.ne']
      rfl
    _ = (∫ x in {x : Ext | R < ‖x.val‖}, riemannNormSq gm x
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := Ext) gm) / (Nat.card Γ : ℝ) := by rw [hid]
    _ ≤ (D*R^(-2*τ)) / (Nat.card Γ : ℝ) := div_le_div_of_nonneg_right hbound hkR.le
    _ = _ := by ring

end IndexTheory
