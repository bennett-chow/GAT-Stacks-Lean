/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckRelabel.Rotation
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans

/-! Reparametrize an entire smooth marked quotient neck by a conjugate original label. -/
noncomputable section
open Set Metric Manifold Function Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone VolumeScales
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "S" => sphere (0:V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩

private theorem image_on_rotated_band {f h : V → ℝ} (O : V ≃ₗᵢ[ℝ] V) {U : Set ℝ}
    (he : ∀ x, ‖x‖ ∈ U → f x = h (O x)) :
    f '' {x | ‖x‖ ∈ U} = h '' {x | ‖x‖ ∈ U} := by
  ext s
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨O x,by change ‖O x‖ ∈ U; rwa [O.norm_map],(he x hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    have hx' : ‖O.symm x‖ ∈ U := (O.symm.norm_map x).symm ▸ hx
    exact ⟨O.symm x,hx',(he _ hx').trans (congrArg h (O.apply_symm_apply x))⟩

/-- An orthogonal conjugacy gives a neck with exactly the prescribed quotient, target
and accuracy. The two Cartesian operator seminorms are unchanged at every scale. -/
theorem IsDyadicQuotientNeck.of_conjugate {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    [IsManifold (𝓡 4) ∞ M] {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
    {Q D : RoundSphereQuotient V 3} {α N : ℕ} {ε : ℝ}
    {P : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞}
    (hP : IsDyadicQuotientNeck g p D α N ε P) (O : V ≃ₗᵢ[ℝ] V)
    (hconj : Q.ρ.range.map (MulAut.conj O).toMonoidHom = D.ρ.range) :
    ∃ E, E.target = P.target ∧ IsDyadicQuotientNeck g p Q α N ε E := by
  obtain ⟨f,_,hf⟩ := exists_round_isometry_of_conjugate Q D O hconj
  let B := (Diffeomorph.refl 𝓘(ℝ) positiveRadius ∞).prodCongr f
  have hcover (x : V) (hx : x ≠ 0) : B (roundShellCover Q x) = roundShellCover D (O x) := by
    let A := roundPolarFour (Diffeomorph.refl (𝓡 3) S ∞)
    obtain ⟨⟨t,u⟩,hh⟩ := A.surjective (⟨x,hx⟩ : puncturedFourSpace)
    have hr : t.val • u.val = x := congrArg Subtype.val hh
    have ho : O (t.val • u.val) = t.val • (sphereDiffeo (n := 3) O u).val := O.map_smul _ _
    rw [← hr,ho,roundShellCover_smul_of_direction,roundShellCover_smul_of_direction]
    exact Prod.ext rfl (hf u)
  let E := B.toPartialDiffeomorph.trans P
  have ht : E.target = P.target := by
    change P.target ∩ P.symm ⁻¹' (univ : Set (positiveRadius × D.Q)) = _
    simp
  let a := dyadicRadius (α+N)/2
  let b := 2*dyadicRadius α
  have ha : 0 < a := half_pos (dyadicRadius_pos _)
  have hs : E.source = (fun z => z.1.val) ⁻¹' Ioo a b := by
    rw [show E.source = _ from PartialDiffeomorph.trans_source B.toPartialDiffeomorph P,
      hP.source]
    change univ ∩ _ = _
    rw [univ_inter]
    rfl
  let U := openCartesianAnnulus a b
  have hMaps : MapsTo (roundShellCover D) U P.source := by
    intro x hx
    rw [hP.source]
    change (roundShellCover D x).1.val ∈ Ioo a b
    rw [roundShellCover_radius D x (norm_ne_zero_iff.mp (ha.trans hx.1).ne')]
    exact hx
  have hsm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (P ∘ roundShellCover D) U :=
    P.contMDiffOn.comp ((roundShellCover_smooth D).mono
      (fun x hx => norm_ne_zero_iff.mp (ha.trans hx.1).ne')) hMaps
  refine ⟨E,ht,hs,ht ▸ hP.capture,ht ▸ hP.enclosure,?_⟩
  intro i
  let s := dyadicRadius (α+i)
  let I := Ioo (s/2) (2*s)
  let A := pullbackMetricCoefficients g (E ∘ roundShellCover Q)
  let C := pullbackMetricCoefficients g (P ∘ roundShellCover D)
  have hj (x : V) (hx : ‖x‖ ∈ I) :
      ‖A x-cartesianFlatMetric‖ = ‖C (O x)-cartesianFlatMetric‖ ∧
      ‖fderiv ℝ A x‖ = ‖fderiv ℝ C (O x)‖ := by
    have hxs : ‖x‖ ∈ Ioo a b := by
      change s/2 < ‖x‖ ∧ ‖x‖ < 2*s at hx
      exact ⟨by dsimp [a,s] at *; linarith [dyadicRadius_antitone (show α+i ≤ α+N by omega)],
        by dsimp [b,s] at *; linarith [dyadicRadius_antitone (Nat.le_add_right α i)]⟩
    have hn : x ≠ 0 := norm_ne_zero_iff.mp (ha.trans hxs.1).ne'
    have ho : O x ∈ U := by change ‖O x‖ ∈ Ioo a b; rwa [O.norm_map]
    apply norm_pullback_jets_of_rotation g O U.isOpen ho hsm
    filter_upwards [puncturedFourSpace.isOpen.mem_nhds (show x ∈ puncturedFourSpace from hn)]
      with z hz
    exact congrArg P (hcover z hz).symm
  change sSup ((fun x => ‖A x-cartesianFlatMetric‖) '' {x | ‖x‖ ∈ I}) +
    s*sSup ((fun x => ‖fderiv ℝ A x‖) '' {x | ‖x‖ ∈ I}) < ε
  rw [image_on_rotated_band (h := fun x => ‖C x-cartesianFlatMetric‖) O (fun x hx => (hj x hx).1),
    image_on_rotated_band (h := fun x => ‖fderiv ℝ C x‖) O (fun x hx => (hj x hx).2)]
  exact hP.metric i

end DifferentialGeometry.FourManifold
