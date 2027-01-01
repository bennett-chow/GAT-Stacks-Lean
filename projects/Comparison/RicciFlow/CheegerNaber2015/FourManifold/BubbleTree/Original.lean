/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Resolution
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.GlobalMesh

/-! The finite tree of original terminal cores under the hypotheses of Theorem 8.63. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- For the original diameter, total-volume, and Ricci hypotheses, a single normalization
gives a finite first generation and recursively resolves every terminal core. Counts, relative
scales and a uniform depth bound precede the original manifold. Smooth cylindrical necks
on the intervals between the selected outer and terminal scales are a separate assertion. -/
theorem exists_global_finite_core_resolution {v D : ℝ} (hv : 0 < v) (hD : 0 ≤ D) :
    ∃ (δ r r₀ u₀ : ℝ) (K₀ N₀ K N depth : ℕ) (hδ : 0 < δ),
      δ ≤ 1 ∧ 0 < r ∧ 0 < r₀ ∧ 0 < u₀ ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (_hg : RiemannianMetricComplete g),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3) →
      (∀ x y, (riemannianEDistOf g x y).toReal ≤ D) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real univ →
      let G := scaleMetric (δ⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hδ)) g
      ∃ S : Finset M, S.card ≤ K₀ ∧ (∀ x : M, ∃ q ∈ S, x ∈ riemannianBallOf g q δ) ∧
        ∀ q ∈ S, ∃ m ≤ N₀, ∃ A : Fin m → LabeledBodyBall M δ,
          Function.Injective (fun a => (A a).center) ∧
          (∀ a, (A a).metric = G ∧ u₀ < dyadicRadius (A a).index ∧
            Nat.card (A a).model.Γ - 1 ≤ depth ∧
            LabeledBodyBall.HasFiniteCoreResolution r r₀ N K (Nat.card (A a).model.Γ - 1) (A a)) ∧
          ∀ z ∈ riemannianBallOf g q δ, (∀ a, z ∉ riemannianBallOf g (A a).center
            (δ * dyadicRadius (A a).index)) → ENNReal.ofReal (δ*u₀) < harmonicRadius g z := by
  classical
  obtain ⟨v',hv',Hvol⟩ := exists_four_volume_lower_bound_of_diameter hv hD
  obtain ⟨t,r,ht,hr,Htree⟩ := exists_finite_terminal_core_resolutions hv'
  let δ := min t 1
  have hδ : 0 < δ := lt_min ht zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right ..
  obtain ⟨r₀,N,K,hr₀,Hres⟩ := Htree δ hδ (min_le_left ..)
  obtain ⟨models,u₀,N₀,hu₀,_,Hbody⟩ := exists_labeled_body_cover hv' hδ
  let depth := models.sup (fun Q => Nat.card Q.Γ)
  obtain ⟨K₀,Hmesh⟩ := exists_global_unit_mesh_of_diameter (div_nonneg hD hδ.le)
  refine ⟨δ,r,r₀,u₀,K₀,N₀,K,N,depth,hδ,hδ₁,hr,hr₀,hu₀,?_⟩
  intro M _ _ _ _ _ _ _ g hg hRic hdiam
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvM
  let G := scaleMetric (δ⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hδ)) g
  let hG : RiemannianMetricComplete G := hg.scaleMetric _ _
  have hfloor := (Hvol M g hg (ricciBoundedBelow_of_metricRicci_norm_le g 3 hRic)
    hdiam hvM).blowup hδ hδ₁
  have hcur z : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ 3*δ := by
    rw [metricRicci_norm_scale, inv_pow, inv_inv]
    exact (mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg δ)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hδ₁ hδ.le])
  have hR := ricciBoundedBelow_of_metricRicci_norm_le G 3 (fun z => (hcur z).trans (by linarith))
  have hD' x y : (riemannianEDistOf G x y).toReal ≤ D/δ := by
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr hδ.le),← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hdiam x y) hδ.le
  obtain ⟨S,hS,hcov⟩ := Hmesh M G hG hR hD'
  have hball q (s : ℝ) : riemannianBallOf G q s = riemannianBallOf g q (δ*s) := by
    have h := riemannianBallOf_scaleMetric (δ⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hδ)) g q (δ*s)
    rwa [Real.sqrt_sq (inv_nonneg.mpr hδ.le),inv_mul_cancel_left₀ hδ.ne'] at h
  refine ⟨S,hS,?_,?_⟩
  · simpa only [hball,mul_one] using hcov
  · intro q _
    obtain ⟨m,hm,y,j,Q,hinj,hj,hout⟩ := Hbody M G hG q hcur (by
      simpa only [one_pow,mul_one] using hfloor q 1 zero_lt_one le_rfl)
    let A (a : Fin m) : LabeledBodyBall M δ := ⟨G,hG,y a,j a,Q a,(hj a).2.2.2⟩
    refine ⟨m,hm,A,hinj,?_,?_⟩
    · intro a
      have h := Finset.le_sup (f := fun Q : RoundSphereQuotient.{0,0} E 3 => Nat.card Q.Γ)
        (hj a).2.1
      exact ⟨rfl,(hj a).2.2.1,(Nat.sub_le _ _).trans h,Hres M (A a) hcur hfloor⟩
    · intro z hz hrest
      have h := hout z (by rwa [hball,mul_one]) (fun a => by rw [hball]; exact hrest a)
      rw [harmonicRadius_scaleMetric g _ (inv_pos.mpr hδ)] at h
      have h' := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top h
      have hc : ENNReal.ofReal δ * ENNReal.ofReal δ⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul hδ.le, mul_inv_cancel₀ hδ.ne', ENNReal.ofReal_one]
      rwa [← mul_assoc,hc,one_mul,← ENNReal.ofReal_mul hδ.le] at h'
end DifferentialGeometry.FourManifold
