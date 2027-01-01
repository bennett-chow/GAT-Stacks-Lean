import RicciFlow.CheegerNaber2015.CodimensionTwo.SecondaryBubble.RegularLimit
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.Euclidean
import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.Blowup

/-! Euclidean pointed identification in the secondary (unrestricted) radius blowup. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- When every bounded region of the secondary rescaling has uniformly positive
harmonic chart radius and vanishing Ricci curvature, a strict subsequence converges
to Euclidean space. Its basepoints need only be bounded in the original Euclidean limit. -/
theorem exists_euclidean_pointed_limit_of_secondary_charts {n : ℕ} (hn : 2 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i) {κ : ℕ → ℝ}
    (hκ : Tendsto κ atTop (𝓝 0)) (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))
    {D : ℝ} {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (0 : Euc n) →
    (∀ᶠ i in atTop, dist (x i) (p i) ≤ D) →
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    (∀ B : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ i in atTop, ∀ y ∈ ball (x i) B,
      HasEllipticChart (g' i) (1 / 2) 2 y r) →
    (∀ B : ℝ, ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ i in atTop, ∀ y ∈ ball (x i) B,
      Real.sqrt (normSq0S (g' i) y 2 (metricRicciAt (g' i) y)) ≤ η i) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoPointedGromovHausdorff (fun i => M (ψ i))
      (fun i => x (ψ i)) (0 : Euc n) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hp hD
  have hsubseq (ρ : ℕ → ℕ) (hρ : StrictMono ρ) := hp.comp hρ.tendsto_atTop
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  dsimp only
  intro hc ha
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hunit : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)) := by
    filter_upwards [hκ.eventually_lt_const zero_lt_one] with i hi
    simpa only [mul_one] using RicciBoundedBelow.mono_deficit hi.le (hRic i)
  have hlow := eventually_blowup_global_ricci_lower M g hunit ht ht0 1 zero_lt_one
  have hcomplete (i : ℕ) : RiemannianMetricComplete (g' i) := (hg i).scaleMetric _ _
  obtain ⟨ψ, hψ, Z, dZ, pr, b, hsec⟩ := exists_pointed_limit_of_eventual_ricci_lower
    M g' hcomplete x (q := 1) zero_le_one (by simpa only [one_pow] using hlow)
  obtain ⟨atlas, smooth, G, hG, hRicG, hd⟩ := exists_ricciFlat_structure_of_uniform_chart_radii
    (fun i => M (ψ i)) (fun i => g' (ψ i)) (fun i => hcomplete (ψ i)) (fun i => x (ψ i)) b
    hsec (fun B => by
      obtain ⟨r, hr, hr1, hh⟩ := hc B; exact ⟨r, hr, hr1, hψ.tendsto_atTop.eventually hh⟩)
    (fun B => by
      obtain ⟨η, hη, hh⟩ := ha B
      exact ⟨η ∘ ψ, hη.comp hψ.tendsto_atTop, hψ.tendsto_atTop.eventually hh⟩)
  have hgeo := exists_geodesic_of_complete_riemannian_pointed_limit (fun i => M (ψ i))
    (fun i => g' (ψ i)) (fun i => hcomplete (ψ i)) (fun i => x (ψ i)) b hsec
  let : PathConnectedSpace Z := ⟨⟨b⟩, fun z w => ⟨(hgeo z w).choose⟩⟩
  have hRic0 : RicciBoundedBelow G 0 := by intro z w; rw [zero_mul, hRicG]; rfl
  let := Manifold.metrizableSpace (𝓡 n) Z
  have hmet := toPseudoMetricSpace_eq_of_riemannianEDistOf_eq_edist G hd
  have H := exists_euclidean_diffeomorph_of_secondary_blowup hn (fun i => M (ψ i))
    (fun i => g (ψ i)) (fun i => hg (ψ i)) (fun i => p (ψ i)) (fun i => x (ψ i))
    (hκ.comp hψ.tendsto_atTop) (fun i => hRic (ψ i)) (fun i => ht (ψ i))
    (ht0.comp hψ.tendsto_atTop) G hG hRic0 b (hsubseq ψ hψ)
    (hψ.tendsto_atTop.eventually hD)
  dsimp only at H
  rw [hmet] at H
  obtain ⟨⟨J, hJ⟩, _⟩ := H hsec
  let E : Euc n ≃ᵢ Z := ⟨J.toEquiv, fun y z => (hd (J y) (J z)).symm.trans
    (edistOf_euclidean_diffeomorph G J hJ y z)⟩
  let e := E.symm.trans (IsometryEquiv.addRight (-(E.symm b)))
  have he : e b = 0 := by simp [e]
  exact ⟨ψ, hψ, he ▸ hsec.map_target_isometryEquiv e⟩

end DifferentialGeometry
