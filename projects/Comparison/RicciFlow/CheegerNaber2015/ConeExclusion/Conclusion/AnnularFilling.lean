import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.AnnularRegion

/-! A smooth-inverse embedding of the actual regular annulus rules out the projective plane. -/
noncomputable section
open Manifold Metric Set
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open Metric.SplitCone
variable {n k : ℕ} {M Z : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]
  [MetricSpace Z] [CompactSpace Z]
local notation:max "Axes" k:arg => EuclideanSpace ℝ (Fin k)
local notation "P" => (Axes k × ℝ)
local notation "c" => ((0, 1) : P)
local notation "U" => positiveRegion k Z

/-- The coordinate projection needed by the compact filling is obtained by composing
the actual inverse embedding with the two smooth model coordinates. -/
theorem not_projectivePlane_of_aligned_annular_neighborhood
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (hn : n = k + 3)
    (p : M) (A : M → SplitCone k Z) (S : SmoothSurfaceLink n k Z) (e : OpenPartialHomeomorph U M)
    (hL : fillingAnnulus k Z ⊆ e.source) :
    letI := S.regionAtlas
    letI := Manifold.metrizableSpace (𝓡 n) M
    letI := g.toPseudoMetricSpace
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target → A p = SplitCone.vertex →
    (∀ x ∈ closedBall p 2, ∀ y ∈ closedBall p 2, |dist (A x) (A y) - dist x y| ≤ 1 / 10000) →
    (∀ y ∈ fillingAnnulus k Z, e y ∈ closedBall p 2) →
    (∀ y ∈ fillingAnnulus k Z, dist (A (e y)) y.val ≤ 1 / 10000) →
      ¬ Nonempty (Z ≃ₜ Projectivization ℝ (Axes 3)) := by
  let := S.regionAtlas
  let := S.regionManifold
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  intro hsm h₀ hd hB hA
  let f := regularAnnularPoint (k := k) (Z := Z)
  let ψ := e ∘ f
  let Q (x : M) := levelParameters (e.symm x : SplitCone k Z)
  have hs : MapsTo f (fillingCylinder k Z) e.source := fun _ ha => hL (mem_image_of_mem _ ha)
  have hsub {r : ℝ} (hr : r ≤ 1 / 4) :
      ball c r ×ˢ (univ : Set Z) ⊆ fillingCylinder k Z := fun _ ha =>
    ⟨(ball_subset_closedBall.trans (closedBall_subset_closedBall hr)) ha.1, ha.2⟩
  apply not_projectivePlane_of_riemannian_annular_embedding g hg hn p A ψ Q h₀ hd
    (fun a ha => hB _ (mem_image_of_mem f ha))
    (fun a ha => by
      have H := hA (f a) (mem_image_of_mem f ha)
      change dist (A (e (regularAnnularPoint a))) (regularAnnularPoint a : SplitCone k Z) ≤ _ at H
      rw [regularAnnularPoint_coe ha] at H
      exact H)
    (e.continuousOn.comp continuousOn_regularAnnularPoint hs)
    (e.injOn.comp injOn_regularAnnularPoint hs)
  · intro r hr
    change IsOpen ((e ∘ f) '' _)
    rw [image_comp]
    exact e.isOpen_image_of_subset_source (isOpen_regularAnnularPoint_image hr.2)
      (fun _ ⟨a, ha, hfa⟩ => hfa ▸ hs (hsub hr.2 ha))
  · apply S.contMDiff_levelParameters.comp_contMDiffOn (hsm.mono _)
    rintro x ⟨a, ha, rfl⟩
    exact e.map_source (hs (hsub le_rfl ha))
  · intro a ha
    change levelParameters (e.symm (e (f a)) : SplitCone k Z) = _
    rw [e.left_inv (hs ha)]
    exact levelParameters_regularAnnularPoint ha

end DifferentialGeometry
