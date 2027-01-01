import IndexTheory.DeRham.SmoothLocalHomologyDim
import IndexTheory.DeRham.LocalRelativeHomologyComparison
import IndexTheory.DeRham.OrientedBallDiffeomorph
import IndexTheory.DeRham.FundamentalClassExistence

/-! # Smooth singular homology near a closed ball

Radial expansion identifies the cohomology outside a closed ball with that of the punctured
model space. The long exact sequence and excision then identify the relative homology used by
local orientation classes.
-/

noncomputable section

open Manifold DifferentialGeometry Set Function TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-- The open complement of the closed radius-`r` ball in the standard model space. -/
def closedBallExterior (m : ℕ) (r : ℝ) : Opens (Fin (m + 1) → ℝ) :=
  ⟨(Metric.closedBall 0 r)ᶜ, Metric.isClosed_closedBall.isOpen_compl⟩

private def radialExpansionScale (m : ℕ) (r : ℝ) : ℝ := (r + 1) / bumpRadius m

private theorem one_le_radialExpansionScale (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ radialExpansionScale m r := by
  have hb : bumpRadius m ≤ 1 := (bumpRadius_lt m).le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [radialExpansionScale, le_div_iff₀ (bumpRadius_pos m), one_mul]
  linarith

private def radialExpansion (m : ℕ) (r : ℝ) (y : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  radialExpansionScale m r • radialPush m y

private theorem radialExpansion_norm (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {y : Fin (m + 1) → ℝ} (hy : y ≠ 0) : r < ‖radialExpansion m r y‖ := by
  have hs : 0 < radialExpansionScale m r := lt_of_lt_of_le zero_lt_one (one_le_radialExpansionScale m hr)
  have h := mul_lt_mul_of_pos_left (bumpRadius_lt_norm_radialPush m hy) hs
  have he : radialExpansionScale m r * bumpRadius m = r + 1 :=
    div_mul_cancel₀ _ (bumpRadius_pos m).ne'
  rw [he] at h
  rw [radialExpansion, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  linarith

private theorem contDiffOn_radialExpansion (m : ℕ) (r : ℝ) :
    ContDiffOn ℝ ∞ (radialExpansion m r) {y | y ≠ 0} := by
  exact (contDiffOn_const : ContDiffOn ℝ ∞
    (fun _ : Fin (m + 1) → ℝ => radialExpansionScale m r) {y | y ≠ 0}).smul
      (contDiffOn_radialPush m)

private theorem closedBallExterior_ne_zero (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (y : closedBallExterior m r) : (y : Fin (m + 1) → ℝ) ≠ 0 := by
  intro hy
  have h := y.2
  change (y : Fin (m + 1) → ℝ) ∉ Metric.closedBall 0 r at h
  exact h (hy ▸ Metric.mem_closedBall_self hr)

/-- The canonical inclusion of the complement of a closed ball into punctured model space. -/
def closedBallExteriorToPuncture (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    closedBallExterior m r → puncturedSpace (Fin (m + 1) → ℝ) :=
  fun y => ⟨y, closedBallExterior_ne_zero m hr y⟩

@[simp] theorem closedBallExteriorToPuncture_coe (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (y : closedBallExterior m r) :
    (closedBallExteriorToPuncture m hr y : Fin (m + 1) → ℝ) = (y : Fin (m + 1) → ℝ) := rfl

theorem contMDiff_closedBallExteriorToPuncture (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (closedBallExteriorToPuncture m hr) :=
  contMDiff_opensRestrict contDiff_id fun _ hy => closedBallExterior_ne_zero m hr ⟨_, hy⟩

private def punctureToExterior (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    puncturedSpace (Fin (m + 1) → ℝ) → closedBallExterior m r :=
  fun y => ⟨radialExpansion m r y, by
    change radialExpansion m r y ∉ Metric.closedBall 0 r
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using radialExpansion_norm m hr y.2⟩

private theorem contMDiff_punctureToExterior (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (punctureToExterior m hr) := by
  apply (ContMDiff.subtypeVal_comp_iff (closedBallExterior m r) _).mp
  have h : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (radialExpansion m r) (puncturedSpace (Fin (m + 1) → ℝ)) :=
    contMDiffOn_iff_contDiffOn.2 (contDiffOn_radialExpansion m r)
  exact h.comp_contMDiff contMDiff_subtype_val fun y => y.2

private def radialExpansionHomotopy (m : ℕ) (r t : ℝ) (y : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  (1 - Real.smoothTransition t) • y + Real.smoothTransition t • radialExpansion m r y

private theorem radialExpansionHomotopy_eq (m : ℕ) (r t : ℝ) (y : Fin (m + 1) → ℝ) :
    radialExpansionHomotopy m r t y =
      (1 + Real.smoothTransition t *
        (radialExpansionScale m r * pushFactor m (sqNorm y) - 1)) • y := by
  unfold radialExpansionHomotopy radialExpansion radialPush
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

private theorem one_le_radialExpansionHomotopyFactor (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (t : ℝ) {y : Fin (m + 1) → ℝ} (hy : y ≠ 0) :
    1 ≤ 1 + Real.smoothTransition t *
      (radialExpansionScale m r * pushFactor m (sqNorm y) - 1) := by
  have hp := one_le_pushFactor m (sqNorm_pos hy)
  have hs := one_le_radialExpansionScale m hr
  have hp' : 1 ≤ radialExpansionScale m r * pushFactor m (sqNorm y) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hp)]
  exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 hp'))

private theorem norm_le_radialExpansionHomotopy (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (t : ℝ) {y : Fin (m + 1) → ℝ} (hy : y ≠ 0) :
    ‖y‖ ≤ ‖radialExpansionHomotopy m r t y‖ := by
  rw [radialExpansionHomotopy_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (le_trans zero_le_one (one_le_radialExpansionHomotopyFactor m hr t hy))]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_radialExpansionHomotopyFactor m hr t hy)

private theorem contMDiff_radialExpansionHomotopy (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun p : ℝ × puncturedSpace (Fin (m + 1) → ℝ) => radialExpansionHomotopy m r p.1 p.2) := by
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × puncturedSpace (Fin (m + 1) → ℝ) => 1 - Real.smoothTransition p.1) :=
    (contDiff_const.sub Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × puncturedSpace (Fin (m + 1) → ℝ) => Real.smoothTransition p.1) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (fun p : ℝ × puncturedSpace (Fin (m + 1) → ℝ) => (p.2 : Fin (m + 1) → ℝ)) :=
    contMDiff_subtype_val.comp contMDiff_snd
  exact (hψ.smul hx).add (hφ.smul
    ((contMDiff_subtype_val.comp (contMDiff_punctureToExterior m hr)).comp contMDiff_snd))

private def punctureExpansionHomotopy (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ℝ × puncturedSpace (Fin (m + 1) → ℝ) → puncturedSpace (Fin (m + 1) → ℝ) :=
  fun p => ⟨radialExpansionHomotopy m r p.1 p.2, by
    have h := (norm_pos_iff.2 p.2.2).trans_le (norm_le_radialExpansionHomotopy m hr p.1 p.2.2)
    exact norm_pos_iff.1 h⟩

private theorem contMDiff_punctureExpansionHomotopy (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (punctureExpansionHomotopy m hr) := by
  apply (ContMDiff.subtypeVal_comp_iff (puncturedSpace (Fin (m + 1) → ℝ)) _).mp
  exact contMDiff_radialExpansionHomotopy m hr

private def exteriorExpansionHomotopy (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ℝ × closedBallExterior m r → closedBallExterior m r :=
  fun p => ⟨radialExpansionHomotopy m r p.1 p.2, by
    have hp : r < ‖(p.2 : Fin (m + 1) → ℝ)‖ := by
      have hy := p.2.2
      change (p.2 : Fin (m + 1) → ℝ) ∉ Metric.closedBall 0 r at hy
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    change _ ∉ Metric.closedBall 0 r
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using
      hp.trans_le (norm_le_radialExpansionHomotopy m hr p.1 (closedBallExterior_ne_zero m hr p.2))⟩

private theorem contMDiff_exteriorExpansionHomotopy (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 1) → ℝ)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (exteriorExpansionHomotopy m hr) := by
  apply (ContMDiff.subtypeVal_comp_iff (closedBallExterior m r) _).mp
  exact (contMDiff_radialExpansionHomotopy m hr).comp
    (contMDiff_fst.prodMk ((contMDiff_closedBallExteriorToPuncture m hr).comp contMDiff_snd))

private theorem punctureExpansionHomotopy_zero (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (y : puncturedSpace (Fin (m + 1) → ℝ)) : punctureExpansionHomotopy m hr (0, y) = y := by
  apply Subtype.ext
  simp [punctureExpansionHomotopy, radialExpansionHomotopy, Real.smoothTransition.zero]

private theorem punctureExpansionHomotopy_one (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (y : puncturedSpace (Fin (m + 1) → ℝ)) :
    punctureExpansionHomotopy m hr (1, y) = closedBallExteriorToPuncture m hr (punctureToExterior m hr y) := by
  apply Subtype.ext
  simp [punctureExpansionHomotopy, radialExpansionHomotopy, closedBallExteriorToPuncture,
    punctureToExterior, Real.smoothTransition.one]

private theorem exteriorExpansionHomotopy_zero (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (y : closedBallExterior m r) : exteriorExpansionHomotopy m hr (0, y) = y := by
  apply Subtype.ext
  simp [exteriorExpansionHomotopy, radialExpansionHomotopy, Real.smoothTransition.zero]

private theorem exteriorExpansionHomotopy_one (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (y : closedBallExterior m r) :
    exteriorExpansionHomotopy m hr (1, y) = punctureToExterior m hr (closedBallExteriorToPuncture m hr y) := by
  apply Subtype.ext
  simp [exteriorExpansionHomotopy, radialExpansionHomotopy, closedBallExteriorToPuncture,
    punctureToExterior, Real.smoothTransition.one]

/-- The complement of a nonnegative-radius closed ball has the smooth singular cohomology of
the punctured model space. The forward map is pullback along the inclusion. -/
def closedBallExteriorCohomologyEquiv (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (puncturedSpace (Fin (m + 1) → ℝ)) k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r) k where
  toFun := smoothCohomologyMap (closedBallExteriorToPuncture m hr) (contMDiff_closedBallExteriorToPuncture m hr) k
  invFun := smoothCohomologyMap (punctureToExterior m hr) (contMDiff_punctureToExterior m hr) k
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv a := by
    have h := (smoothCohomologyMap_comp (closedBallExteriorToPuncture m hr)
      (contMDiff_closedBallExteriorToPuncture m hr) (punctureToExterior m hr)
      (contMDiff_punctureToExterior m hr) k).symm.trans
        ((smoothCohomologyMap_eq_of_homotopy contMDiff_id _
          (contMDiff_punctureExpansionHomotopy m hr) (punctureExpansionHomotopy_zero m hr)
          (punctureExpansionHomotopy_one m hr) k).symm.trans (smoothCohomologyMap_id k))
    exact LinearMap.congr_fun h a
  right_inv a := by
    have h := (smoothCohomologyMap_comp (punctureToExterior m hr)
      (contMDiff_punctureToExterior m hr) (closedBallExteriorToPuncture m hr)
      (contMDiff_closedBallExteriorToPuncture m hr) k).symm.trans
        ((smoothCohomologyMap_eq_of_homotopy contMDiff_id _
          (contMDiff_exteriorExpansionHomotopy m hr) (exteriorExpansionHomotopy_zero m hr)
          (exteriorExpansionHomotopy_one m hr) k).symm.trans (smoothCohomologyMap_id k))
    exact LinearMap.congr_fun h a

/-- The forward cohomology equivalence is pullback along the canonical inclusion. -/
@[simp] theorem closedBallExteriorCohomologyEquiv_apply (m : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (k : ℕ) (z : smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ)
      (puncturedSpace (Fin (m + 1) → ℝ)) k) :
    closedBallExteriorCohomologyEquiv m hr k z =
      smoothCohomologyMap (closedBallExteriorToPuncture m hr)
        (contMDiff_closedBallExteriorToPuncture m hr) k z := rfl

/-- The Betti numbers of the complement of a closed ball are those of the sphere. -/
theorem cohomology_closedBallExterior (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    FiniteDimensional ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r) k) ∧
      Module.finrank ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r) k) =
          sphereBetti m k := by
  obtain ⟨hf, hd⟩ := cohomology_puncturedSpace
    (E := Fin (m + 1) → ℝ) (m := m) (Module.finrank_fin_fun ℝ) k
  let e := closedBallExteriorCohomologyEquiv m hr k
  exact ⟨e.finiteDimensional, e.finrank_eq.symm.trans hd⟩

/-- Smooth singular homology outside a closed ball has the sphere's Betti numbers. -/
theorem homology_closedBallExterior (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    FiniteDimensional ℝ
        (smoothSingularHomology 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r) k) ∧
      Module.finrank ℝ
        (smoothSingularHomology 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r) k) =
          sphereBetti m k := by
  obtain ⟨hf, hd⟩ := cohomology_closedBallExterior m hr k
  let e := kroneckerPairingEquiv (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) (M := closedBallExterior m r) k
  have : FiniteDimensional ℝ (Module.Dual ℝ
      (smoothSingularHomology 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r) k)) :=
    e.finiteDimensional
  refine ⟨(Module.finite_dual_iff ℝ).1 this, ?_⟩
  rw [← Subspace.dual_finrank_eq, ← e.finrank_eq, hd]

private theorem subsingleton_relHomology_zero_of_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Set V) (hA : A.Nonempty) :
    Subsingleton (relHomology 𝓘(ℝ, V) V A 0) := by
  have hc : Subsingleton (relCohomology 𝓘(ℝ, V) V A 0) := by
    suffices h : ∀ z : relCohomology 𝓘(ℝ, V) V A 0, z = 0 from
      ⟨fun x y => (h x).trans (h y).symm⟩
    intro z
    obtain ⟨f, rfl⟩ := relCocycleClass_surjective A 0 z
    have hf : smoothCoboundary 0 ((f : relCochains 𝓘(ℝ, V) A 0) :
        SmoothCochain 𝓘(ℝ, V) V 0) = 0 := congrArg Subtype.val (mem_relCocycles.1 f.2)
    have hconst := smoothCocycle_zero_eq_const_of_contraction contMDiff_smul_contraction
      (c := (0 : V)) (fun x => zero_smul ℝ x) (fun x => one_smul ℝ x) _ hf
    obtain ⟨a, ha⟩ := hA
    have hfa := (f : relCochains 𝓘(ℝ, V) A 0).2 (SmoothSimplex.const a 0) (fun _ => ha)
    have hval : ((f : relCochains 𝓘(ℝ, V) A 0) : SmoothCochain 𝓘(ℝ, V) V 0) = 0 := by
      rw [hconst]
      funext σ
      have h := congrFun hconst (SmoothSimplex.const a 0)
      rw [hfa] at h
      exact h.symm
    have hzero : f = 0 := Subtype.ext (Subtype.ext hval)
    rw [hzero, map_zero]
  exact subsingleton_of_subsingleton_dual
    (relKroneckerPairingEquiv (I := 𝓘(ℝ, V)) (M := V) A 0).symm.toEquiv.subsingleton

private theorem closedBallExterior_nonempty (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (closedBallExterior m r : Set (Fin (m + 1) → ℝ)).Nonempty := by
  let y : puncturedSpace (Fin (m + 1) → ℝ) := ⟨fun _ => 1, by
    intro h
    have h0 := congrFun h 0
    norm_num at h0⟩
  exact ⟨punctureToExterior m hr y, (punctureToExterior m hr y).2⟩

private theorem injective_relConnectingOpen_space {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Opens V) (j : ℕ) :
    Function.Injective (relConnectingOpen 𝓘(ℝ, V) A j).hom := by
  have hex := openPair_exact_relative (I := 𝓘(ℝ, V)) A j
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have := subsingleton_homology_space (E := V) j
  rw [← LinearMap.ker_eq_bot]
  exact hex.symm.trans (LinearMap.range_eq_bot.2 (Subsingleton.elim _ _))

private theorem range_relConnectingOpen_space {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Opens V) (j : ℕ) :
    LinearMap.range (relConnectingOpen 𝓘(ℝ, V) A j).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (openInclusionHom 𝓘(ℝ, V) A) j).hom := by
  have hex := openPair_exact_connecting (I := 𝓘(ℝ, V)) A j
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  exact hex

private theorem surjective_homologyMap_openInclusionHom_zero_of_nonempty {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Opens V) (hA : (A : Set V).Nonempty) :
    Function.Surjective (HomologicalComplex.homologyMap (openInclusionHom 𝓘(ℝ, V) A) 0).hom := by
  have := subsingleton_relHomology_zero_of_nonempty (A : Set V) hA
  have hex := openPair_exact_middle (I := 𝓘(ℝ, V)) A 0
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  rw [← LinearMap.range_eq_top]
  exact hex.trans (LinearMap.ker_eq_top.2 (Subsingleton.elim _ _))

/-- The relative homology of model space modulo the exterior of a closed ball is one-dimensional
in top degree and vanishes in every other degree. -/
theorem relHomology_closedBallExterior (m : ℕ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    FiniteDimensional ℝ
      (relHomology 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (closedBallExterior m r) k) ∧
      Module.finrank ℝ
        (relHomology 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (closedBallExterior m r) k) =
          if k = m + 1 then 1 else 0 := by
  have hA : ∀ j, FiniteDimensional ℝ ((smoothChainComplex 𝓘(ℝ, Fin (m + 1) → ℝ)
      (closedBallExterior m r)).homology j) ∧
      Module.finrank ℝ ((smoothChainComplex 𝓘(ℝ, Fin (m + 1) → ℝ)
      (closedBallExterior m r)).homology j) = sphereBetti m j :=
    fun j => homology_closedBallExterior m hr j
  match k with
  | 0 =>
    have := subsingleton_relHomology_zero_of_nonempty
      (closedBallExterior m r : Set (Fin (m + 1) → ℝ)) (closedBallExterior_nonempty m hr)
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton]
    simp
  | 1 =>
    have := (hA 0).1
    have hinj := injective_relConnectingOpen_space (closedBallExterior m r) 0
    refine ⟨Module.Finite.of_injective _ hinj, ?_⟩
    have hsurj := surjective_homologyMap_openInclusionHom_zero_of_nonempty
      (closedBallExterior m r) (closedBallExterior_nonempty m hr)
    have hd := LinearMap.finrank_range_add_finrank_ker
      (HomologicalComplex.homologyMap
        (openInclusionHom 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r)) 0).hom
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, ← range_relConnectingOpen_space,
      LinearMap.finrank_range_of_inj hinj, (hA 0).2] at hd
    have h0 : Module.finrank ℝ ((smoothChainComplex 𝓘(ℝ, Fin (m + 1) → ℝ)
        (Fin (m + 1) → ℝ)).homology 0) = 1 := (homology_space (E := Fin (m + 1) → ℝ) 0).2
    rw [h0] at hd
    cases m with
    | zero => simp [sphereBetti] at hd ⊢; omega
    | succ m => simp [sphereBetti] at hd ⊢; omega
  | j + 2 =>
    have := (hA (j + 1)).1
    have := subsingleton_homology_space (E := Fin (m + 1) → ℝ) j
    have hbij : Function.Bijective
        (relConnectingOpen 𝓘(ℝ, Fin (m + 1) → ℝ) (closedBallExterior m r) (j + 1)).hom := by
      refine ⟨injective_relConnectingOpen_space (closedBallExterior m r) (j + 1), ?_⟩
      rw [← LinearMap.range_eq_top, range_relConnectingOpen_space]
      exact LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
    let e := LinearEquiv.ofBijective _ hbij
    refine ⟨e.symm.finiteDimensional, ?_⟩
    rw [e.finrank_eq, (hA (j + 1)).2]
    cases m with
    | zero => simp [sphereBetti]
    | succ m => simp [sphereBetti]

namespace OrientedBallParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)} (ψ : OrientedBallParam m o)

omit [I.Boundaryless] [T2Space M] in
private theorem closedBall_subset_domain {r : ℝ} (hr : r ≤ 1) :
    Metric.closedBall 0 r ⊆ ψ.domain :=
  (Metric.closedBall_subset_closedBall hr).trans ψ.closedBall_subset

omit [I.Boundaryless] [T2Space M] in
/-- The image of a closed ball contained in the parametrization domain is compact. -/
theorem isCompact_ballImage {r : ℝ} (hr : r ≤ 1) : IsCompact (ψ.ballImage r) :=
  (isCompact_closedBall 0 r).image_of_continuousOn
    (ψ.contMDiffOn.continuousOn.mono (ψ.closedBall_subset_domain hr))

private def ballExteriorOpens (r : ℝ) (hr : r ≤ 1) : Opens M :=
  ⟨(ψ.ballImage r)ᶜ, (ψ.isCompact_ballImage hr).isClosed.isOpen_compl⟩

omit [I.Boundaryless] [T2Space M] in
private theorem exterior_domain_cover {r : ℝ} (hr : r ≤ 1) :
    closedBallExterior m r ⊔ ψ.domainOpens = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ (Metric.closedBall 0 r)ᶜ ∪ ψ.domain
  by_cases hx : x ∈ Metric.closedBall 0 r
  · exact Or.inr (ψ.closedBall_subset_domain hr hx)
  · exact Or.inl hx

omit [I.Boundaryless] in
private theorem exterior_image_cover {r : ℝ} (hr : r ≤ 1) :
    ψ.ballExteriorOpens r hr ⊔ ψ.imageOpens = ⊤ := by
  apply top_unique
  intro x _
  change x ∈ (ψ.ballImage r)ᶜ ∪ (ψ.toFun '' ψ.domain)
  by_cases hx : x ∈ ψ.ballImage r
  · obtain ⟨y, hy, rfl⟩ := hx
    exact Or.inr ⟨y, ψ.closedBall_subset_domain hr hy, rfl⟩
  · exact Or.inl hx

private theorem diffeomorph_mapsTo_exterior {r : ℝ} (hr : r ≤ 1) :
    Set.MapsTo ψ.diffeomorph
      {x : ψ.domainOpens | (x : Fin (m + 1) → ℝ) ∈ closedBallExterior m r}
      {y : ψ.imageOpens | (y : M) ∈ ψ.ballExteriorOpens r hr} := by
  intro x hx hy
  obtain ⟨z, hz, hzx⟩ := hy
  have heq : z = (x : Fin (m + 1) → ℝ) :=
    ψ.injOn (ψ.closedBall_subset_domain hr hz) x.2 hzx
  exact hx (heq ▸ hz)

private theorem diffeomorph_symm_mapsTo_exterior {r : ℝ} (hr : r ≤ 1) :
    Set.MapsTo ψ.diffeomorph.symm
      {y : ψ.imageOpens | (y : M) ∈ ψ.ballExteriorOpens r hr}
      {x : ψ.domainOpens | (x : Fin (m + 1) → ℝ) ∈ closedBallExterior m r} := by
  intro y hy hx
  exact hy ⟨ψ.diffeomorph.symm y, hx, ψ.toFun_diffeomorph_symm y⟩

private def imageExcisionEquiv {r : ℝ} (hr : r ≤ 1) (k : ℕ) :
    locRelHomology I {y : ψ.imageOpens | (y : M) ∈ ψ.ballExteriorOpens r hr} k ≃ₗ[ℝ]
      locRelHomology I (ψ.ballImage r)ᶜ k :=
  locRelHomologyExcisionEquiv (I := I) (ψ.ballExteriorOpens r hr) ψ.imageOpens
    (ψ.exterior_image_cover hr) k

private def domainExcisionEquiv {r : ℝ} (hr : r ≤ 1) (k : ℕ) :
    locRelHomology 𝓘(ℝ, Fin (m + 1) → ℝ)
      {x : ψ.domainOpens | (x : Fin (m + 1) → ℝ) ∈ closedBallExterior m r} k ≃ₗ[ℝ]
      locRelHomology 𝓘(ℝ, Fin (m + 1) → ℝ)
        (closedBallExterior m r : Set (Fin (m + 1) → ℝ)) k :=
  locRelHomologyExcisionEquiv (I := 𝓘(ℝ, Fin (m + 1) → ℝ))
    (closedBallExterior m r) ψ.domainOpens (ψ.exterior_domain_cover hr) k

private def chartExteriorEquiv {r : ℝ} (hr : r ≤ 1) (k : ℕ) :
    locRelHomology 𝓘(ℝ, Fin (m + 1) → ℝ)
      {x : ψ.domainOpens | (x : Fin (m + 1) → ℝ) ∈ closedBallExterior m r} k ≃ₗ[ℝ]
      locRelHomology I {y : ψ.imageOpens | (y : M) ∈ ψ.ballExteriorOpens r hr} k :=
  locRelHomologyEquivOfDiffeomorph ψ.diffeomorph
    (ψ.diffeomorph_mapsTo_exterior hr) (ψ.diffeomorph_symm_mapsTo_exterior hr) k

/-- Local relative homology at a chart ball is the relative homology of its model-space ball.
The equivalence is induced by excision, the chart diffeomorphism, and the comparison of
relative homology presentations. -/
def locRelHomologyBallEquivModel {r : ℝ} (hr : r ≤ 1) (k : ℕ) :
    locRelHomology I (ψ.ballImage r)ᶜ k ≃ₗ[ℝ]
      relHomology 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (closedBallExterior m r) k :=
  (ψ.imageExcisionEquiv hr k).symm.trans
    ((ψ.chartExteriorEquiv hr k).symm.trans
      ((ψ.domainExcisionEquiv hr k).trans
        (locRelHomologyEquiv 𝓘(ℝ, Fin (m + 1) → ℝ)
          (closedBallExterior m r : Set (Fin (m + 1) → ℝ)) k)))

/-- The local relative homology at an oriented chart ball is one-dimensional in top degree
and vanishes in all other degrees. -/
theorem locRelHomology_ballImage {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) (k : ℕ) :
    FiniteDimensional ℝ (locRelHomology I (ψ.ballImage r)ᶜ k) ∧
      Module.finrank ℝ (locRelHomology I (ψ.ballImage r)ᶜ k) =
        if k = m + 1 then 1 else 0 := by
  obtain ⟨hf, hd⟩ := relHomology_closedBallExterior m hr0 k
  let e := ψ.locRelHomologyBallEquivModel hr k
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans hd⟩

end OrientedBallParam

/-- Local homology at every sufficiently small oriented chart ball is one-dimensional. -/
theorem localHomologyOneDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {m : ℕ} (o : ManifoldOrientation I M (m + 1)) : LocalHomologyOneDim o := by
  intro ψ r hr0 hr
  have hr1 : r ≤ 1 := hr.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  simpa using (ψ.locRelHomology_ballImage hr0.le hr1 (m + 1)).2

end IndexTheory.DeRham
