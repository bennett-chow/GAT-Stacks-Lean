import IndexTheory.Geometry.ProductNeckDoubleOrientAtlas
import IndexTheory.Integration.ProductVolume4

/-!
# Extending the neck orientation condition across the boundary

If the neck `c : Y × (−ε, ε) → M` carries the time-first orientation to `o` for negative times,
it does so for all times: the agreement of the two smooth orientations is locally constant on the
neck and each line `{z} × (−ε, ε)` is connected (`neck_orientation_extend`).
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

theorem reindex_reindex' {V : Type*} [AddCommGroup V] [Module ℝ V] {ι ι' ι'' : Type*}
    (e₁ : ι ≃ ι') (e₂ : ι' ≃ ι'') (x : Orientation ℝ V ι) :
    Orientation.reindex ℝ V e₂ (Orientation.reindex ℝ V e₁ x) =
      Orientation.reindex ℝ V (e₁.trans e₂) x := by
  induction x using Module.Ray.ind ℝ with
  | h v hv =>
    simp only [Orientation.reindex_apply, AlternatingMap.domDomCongr_trans]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞} {ε : ℝ}

/-- **The neck orientation condition extends to all times.** -/
theorem neck_orientation_extend (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (o : ManifoldOrientation (𝓡 4) M 4)
    (hor : ∀ z t (ht : t ∈ Ioo (-ε) 0), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞
        (hsrc ⟨mem_univ z, ht.1, ht.2.trans hε⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t))) :
    ∀ z t (ht : t ∈ Ioo (-ε) ε), Orientation.map (Fin 4)
      ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞ (hsrc ⟨mem_univ z, ht⟩)).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        ((timeFirstOrientation h oY).orientation (z, t)) = o.orientation (c (z, t)) := by
  classical
  let oo : M → Orientation ℝ E4 (Fin 4) := fun y => o.orientation y
  let TF : Y × ℝ → Orientation ℝ (E3 × ℝ) (Fin 4) := fun p => (timeFirstOrientation h oY).orientation p
  let W : TopologicalSpace.Opens (Y × ℝ) := ⟨c.source, c.open_source⟩
  let f : W → M := fun p => c p.val
  have hf : ContMDiff IR (𝓡 4) ∞ f := fun p =>
    (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds p.2)).comp p
      ((contMDiff_subtype_val (I := IR) (U := W) (n := ∞)) p)
  have hmf : ∀ (p : W) (v : E3 × ℝ), mfderiv IR (𝓡 4) f p v = mfderiv IR (𝓡 4) c p.val v := by
    intro p v
    have hd1 : MDifferentiableAt IR (𝓡 4) c p.val := c.mdifferentiableAt (by simp) p.2
    have hd2 : MDifferentiableAt IR IR (Subtype.val : W → Y × ℝ) p :=
      ((contMDiff_subtype_val (I := IR) (U := W) (n := ∞)) p).mdifferentiableAt (by simp)
    have hc := mfderiv_comp p hd1 hd2
    change mfderiv IR (𝓡 4) (c ∘ Subtype.val) p v = _
    rw [hc, DifferentialGeometry.mfderiv_subtype_val]
    rfl
  have hbij : ∀ p : W, Function.Bijective (mfderiv IR (𝓡 4) f p) := by
    intro p
    have hb := ((c.isLocalDiffeomorphAt IR (𝓡 4) ∞ p.2).mfderivToContinuousLinearEquiv
      (by simp)).bijective
    have he : (mfderiv IR (𝓡 4) f p : E3 × ℝ → E4) = mfderiv IR (𝓡 4) c p.val := funext (hmf p)
    rw [he]
    exact hb
  have hdim3 : Module.finrank ℝ (E3 × ℝ) = 4 := by simp [Module.finrank_prod]
  let r4 : Fin 4 ≃ Fin (Module.finrank ℝ E4) := finCongr finrank_euclideanSpace_fin.symm
  let r3 : Fin 4 ≃ Fin (Module.finrank ℝ (E3 × ℝ)) := finCongr hdim3.symm
  let soo : SmoothOrientation (𝓡 4) M :=
    smoothOrientationOfManifoldOrientation (𝓡 4) (reindexMO (𝓡 4) r4 o)
  let so1 : SmoothOrientation IR W := pullbackSmoothOrientation IR (𝓡 4) f hf hbij soo
  let soT : SmoothOrientation IR (Y × ℝ) :=
    smoothOrientationOfManifoldOrientation IR (reindexMO IR r3 (timeFirstOrientation h oY))
  let so2 : SmoothOrientation IR W := restrictSmoothOrientation IR W soT
  have hlc := smoothOrientation_agreement_locallyConstant IR so1 so2
  -- the agreement of the two orientations is the neck condition
  have key : ∀ (p : W) (L : (E3 × ℝ) ≃ₗ[ℝ] E4), (∀ v, L v = mfderiv IR (𝓡 4) c p.val v) →
      (so1.val p = so2.val p ↔ Orientation.map (Fin 4) L (TF p.val) = oo (c p.val)) := by
    intro p L hL
    set d := differentialEquivOfBijective IR (𝓡 4) f hbij p
    have hd : ∀ v, d v = L v := fun v => by
      rw [differentialEquivOfBijective_apply, hmf, hL]
    have h1 : so1.val p = Orientation.reindex ℝ (E3 × ℝ) r3
        (Orientation.map (Fin 4) L.symm (oo (c p.val))) := by
      change Orientation.reindex ℝ (E3 × ℝ) (finCongr d.symm.toLinearEquiv.finrank_eq)
        (Orientation.map _ d.symm.toLinearEquiv
          (Orientation.reindex ℝ E4 r4 (oo (c p.val)))) = _
      rw [← reindex_map_comm', reindex_reindex']
      have hr : r4.trans (finCongr d.symm.toLinearEquiv.finrank_eq) = r3 :=
        Equiv.ext fun i => Fin.ext rfl
      rw [hr]
      congr 1
      refine map_congr' (fun v => ?_) _
      change d.symm v = L.symm v
      rw [ContinuousLinearEquiv.symm_apply_eq, hd, LinearEquiv.apply_symm_apply]
    have h2 : so2.val p = Orientation.reindex ℝ (E3 × ℝ) r3 (TF p.val) := rfl
    rw [h1, h2]
    constructor
    · intro he
      have he' := (Orientation.reindex ℝ (E3 × ℝ) r3).injective he
      rw [← he']
      change Orientation.map (Fin 4) L (Orientation.map (Fin 4) L.symm (oo (c p.val))) = _
      rw [← map_trans']
      rw [LinearEquiv.symm_trans_self, Orientation.map_refl]
      rfl
    · intro he
      congr 1
      rw [← he, ← map_trans', LinearEquiv.self_trans_symm, Orientation.map_refl]
      rfl
  intro z t ht
  -- the base point at time `−ε/2`
  have ht₀ : -(ε / 2) ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  let p₀ : W := ⟨(z, -(ε / 2)), hsrc ⟨mem_univ z, ht₀.1, ht₀.2.trans hε⟩⟩
  have h₀ : so1.val p₀ = so2.val p₀ :=
    (key p₀ _ (fun v => rfl)).mpr (hor z (-(ε / 2)) ht₀)
  -- the line through `z`
  let γ : Ioo (-ε) ε → W := fun s => ⟨(z, s.val), hsrc ⟨mem_univ z, s.2⟩⟩
  have hγ : Continuous γ :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have : PreconnectedSpace (Ioo (-ε) ε) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have hc := (hlc.comp_continuous hγ).apply_eq_of_preconnectedSpace ⟨t, ht⟩
    ⟨-(ε / 2), ⟨by linarith, by linarith⟩⟩
  have h₁ : so1.val (γ ⟨t, ht⟩) = so2.val (γ ⟨t, ht⟩) := by
    have hc' : (so1.val (γ ⟨t, ht⟩) = so2.val (γ ⟨t, ht⟩)) = (so1.val p₀ = so2.val p₀) := hc
    rw [hc']
    exact h₀
  exact (key (γ ⟨t, ht⟩) _ (fun v => rfl)).mp h₁

end NeckDouble

end IndexTheory
