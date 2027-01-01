import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Original.GeometricCatalogue

/-! A single finite catalogue valid throughout the indicated geometric parameter class. -/
noncomputable section
open Set Metric Manifold TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry DifferentialGeometry.HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
universe u

/-- An actual smooth four-manifold used as a model for an open body neighborhood. -/
structure SmoothFourBodyModel where
  carrier : Type u
  [top : TopologicalSpace carrier]
  [charts : ChartedSpace E carrier]
  [smooth : IsManifold (𝓡 4) ∞ carrier]

attribute [instance] SmoothFourBodyModel.top SmoothFourBodyModel.charts SmoothFourBodyModel.smooth

private def openModel {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
    (U : Opens M) : SmoothFourBodyModel.{u} := ⟨U⟩

private structure Sample (κ R r : ℝ) where
  M : Type u
  [top : TopologicalSpace M]
  [chart : ChartedSpace E M]
  [smooth : IsManifold (𝓡 4) ∞ M]
  [hausdorff : T2Space M]
  [hausdorff_tangent : T2Space (TangentBundle (𝓡 4) M)]
  [sigmaCompact : SigmaCompactSpace M]
  [connected : ConnectedSpace M]
  g : SmoothRiemannianMetric (𝓡 4) M
  complete : RiemannianMetricComplete g
  p : M
  K : Set M
  ric : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g (3 * (-(κ ^ 2)))
  regular : ∀ x ∈ K, ENNReal.ofReal r < harmonicRadius g x
  bounded : K ⊆ riemannianClosedBallOf g p R

attribute [instance] Sample.top Sample.chart Sample.smooth Sample.hausdorff Sample.hausdorff_tangent
  Sample.sigmaCompact Sample.connected

private theorem exists_models_all_samples {κ R r : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ F : Finset SmoothFourBodyModel.{u}, ∀ S : Sample.{u} κ R r,
      ∃ P ∈ F, ∃ W : Opens S.M, bodyTube S.g S.K (r / 2) ⊆ W ∧
        (W : Set S.M) ⊆ bodyTube S.g S.K r ∧ Nonempty (W ≃ₘ⟮𝓡 4, 𝓡 4⟯ P.carrier) := by
  classical
  let A := {S : Sample.{u} κ R r // S.K.Nonempty}
  obtain ⟨T,B,hB,hall⟩ := exists_finite_four_body_tube_catalogue (A := A) (fun i => i.val.M)
    (fun i => i.val.g) (fun i => i.val.complete) (fun i => i.val.p) (fun i => i.val.K)
    (fun i => i.property) hκ hR hr (fun i => i.val.ric) (fun i => i.val.regular)
    (fun i => i.val.bounded)
  let F := Finset.univ.image (fun j : T => openModel (B j))
  have hgood (S : Sample.{u} κ R r) (hK : S.K.Nonempty) :
      ∃ P ∈ F, ∃ W : Opens S.M, bodyTube S.g S.K (r/2) ⊆ W ∧
        (W : Set S.M) ⊆ bodyTube S.g S.K r ∧ Nonempty (W ≃ₘ⟮𝓡 4, 𝓡 4⟯ P.carrier) := by
    obtain ⟨j,W,h₁,h₂,hd⟩ := hall ⟨S,hK⟩
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ j),W,h₁,h₂,hd⟩
  by_cases hz : ∃ S : Sample.{u} κ R r, S.K = ∅
  · obtain ⟨S₀,_⟩ := hz
    let Z := openModel (⊥ : Opens S₀.M)
    refine ⟨insert Z F,fun S => ?_⟩
    rcases eq_empty_or_nonempty S.K with hK | hK
    · let W : Opens S.M := ⊥
      have hW : IsEmpty W := ⟨fun x => x.property⟩
      have hZ : IsEmpty Z.carrier := ⟨fun x => x.property⟩
      let e : W ≃ₘ⟮𝓡 4, 𝓡 4⟯ Z.carrier :=
        { toEquiv := Equiv.equivOfIsEmpty _ _
          contMDiff_toFun := fun x => isEmptyElim x
          contMDiff_invFun := fun x => isEmptyElim x }
      exact ⟨Z,Finset.mem_insert_self ..,W,by simp [bodyTube,hK,W],by simp [W],⟨e⟩⟩
    · obtain ⟨P,hP,W,hW⟩ := hgood S hK
      exact ⟨P,Finset.mem_insert_of_mem hP,W,hW⟩
  · exact ⟨F,fun S => hgood S (nonempty_iff_ne_empty.mpr fun h => hz ⟨S,h⟩)⟩

/-- One finite set of genuine smooth four-manifolds, depending only on the three geometric
parameters, represents all admissible half-radius to full-radius tube neighborhoods. -/
theorem exists_uniform_four_body_models {κ R r : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ F : Finset SmoothFourBodyModel.{u},
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M), RiemannianMetricComplete g → ∀ (p : M) (K : Set M),
      Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g (3 * (-(κ ^ 2))) →
      (∀ x ∈ K, ENNReal.ofReal r < harmonicRadius g x) → K ⊆ riemannianClosedBallOf g p R →
      ∃ P ∈ F, ∃ W : Opens M, bodyTube g K (r / 2) ⊆ W ∧ (W : Set M) ⊆ bodyTube g K r ∧
        Nonempty (W ≃ₘ⟮𝓡 4, 𝓡 4⟯ P.carrier) := by
  obtain ⟨F,hF⟩ := exists_models_all_samples.{u} hκ hR hr
  refine ⟨F,?_⟩
  intro M _ _ _ _ _ _ _ g hg p K hRic hreg hbound
  exact hF ⟨M,g,hg,p,K,hRic,hreg,hbound⟩

end DifferentialGeometry.FourManifold
