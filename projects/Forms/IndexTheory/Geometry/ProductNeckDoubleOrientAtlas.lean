import IndexTheory.Geometry.ProductNeckDoubleMetricAtlas
import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-!
# Orientations from an oriented atlas

`exists_orientation_of_atlas`: patches `e i : M ⇢ D` covering `D`, each with a sign `σ i`, whose
transitions carry `σ i · o` to `σ j · o`, induce an orientation `o_D` of `D` with
`(e i)_* (σ i · o) = o_D`.
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)

section Linear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- `x` or `−x` according to a sign. -/
def bsign (b : Bool) {ι : Type*} (x : Orientation ℝ V ι) : Orientation ℝ V ι :=
  if b then x else -x

theorem map_bsign (b : Bool) {ι : Type*} (f : V ≃ₗ[ℝ] W) (x : Orientation ℝ V ι) :
    Orientation.map ι f (bsign b x) = bsign b (Orientation.map ι f x) := by
  cases b <;> simp [bsign, Orientation.map_neg]

theorem reindex_bsign (b : Bool) {ι ι' : Type*} (e : ι ≃ ι') (x : Orientation ℝ V ι) :
    Orientation.reindex ℝ V e (bsign b x) = bsign b (Orientation.reindex ℝ V e x) := by
  cases b <;> simp [bsign, Orientation.reindex_neg]

theorem reindex_map_comm' {ι ι' : Type*} (e : ι ≃ ι') (f : V ≃ₗ[ℝ] W) (o : Orientation ℝ V ι) :
    Orientation.reindex ℝ W e (Orientation.map ι f o) =
      Orientation.map ι' f (Orientation.reindex ℝ V e o) := by
  induction o using Module.Ray.ind ℝ with
  | h v hv =>
    have hfun : AlternatingMap.domDomCongr e (v.compLinearMap (f.symm : W →ₗ[ℝ] V)) =
        AlternatingMap.compLinearMap (AlternatingMap.domDomCongr e v) (f.symm : W →ₗ[ℝ] V) := by
      ext g
      rfl
    simp only [Orientation.map_apply, Orientation.reindex_apply, hfun]

theorem map_trans' {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} (e : V ≃ₗ[ℝ] W)
    (f : W ≃ₗ[ℝ] U) (o : Orientation ℝ V ι) :
    Orientation.map ι (e.trans f) o = Orientation.map ι f (Orientation.map ι e o) := by
  induction o using Module.Ray.ind ℝ with | h v hv => rfl

theorem map_congr' {ι : Type*} {e f : V ≃ₗ[ℝ] W} (h : ∀ v, e v = f v) (o : Orientation ℝ V ι) :
    Orientation.map ι e o = Orientation.map ι f o := by
  rw [LinearEquiv.ext h]

end Linear

/-- Reindexing a manifold orientation. -/
def reindexMO {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] {n m : ℕ} (e : Fin n ≃ Fin m) (o : ManifoldOrientation I X n) :
    ManifoldOrientation I X m where
  dimension_eq := o.dimension_eq.trans (by simpa using Fintype.card_congr e)
  orientation x := Orientation.reindex ℝ (TangentSpace I x) e (o.orientation x)
  locally_constant p x hx := by
    obtain ⟨U, hUo, hxU, hU, h⟩ := o.locally_constant p x hx
    refine ⟨U, hUo, hxU, hU, fun y hy => ?_⟩
    have h1 := reindex_map_comm' e (tangentChartEquiv I X p y (hU hy)) (o.orientation y)
    have h2 := reindex_map_comm' e (tangentChartEquiv I X p x hx) (o.orientation x)
    exact h1.symm.trans ((congrArg (Orientation.reindex ℝ E e) (h y hy)).trans h2)

section Atlas

variable {M D : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace D] [ChartedSpace E4 D] [IsManifold (𝓡 4) ∞ D]
  {ι : Type} (e : ι → PartialDiffeomorph (𝓡 4) (𝓡 4) M D ∞)

/-- **Oriented atlas ⇒ orientation.** -/
theorem exists_orientation_of_atlas (o : ManifoldOrientation (𝓡 4) M 4) (σ : ι → Bool)
    (hcover : ∀ w : D, ∃ i, w ∈ (e i).target)
    (hτ : ∀ i j x, x ∈ (e i).source → e i x ∈ (e j).target →
      ∀ L : TangentSpace (𝓡 4) x ≃ₗ[ℝ] TangentSpace (𝓡 4) ((e j).symm (e i x)),
        (∀ v, L v = mfderiv (𝓡 4) (𝓡 4) (fun y => (e j).symm (e i y)) x v) →
        Orientation.map (Fin 4) L (bsign (σ i) (o.orientation x)) =
          bsign (σ j) (o.orientation ((e j).symm (e i x)))) :
    ∃ oD : ManifoldOrientation (𝓡 4) D 4, ∀ i x, x ∈ (e i).source →
      ∀ L : TangentSpace (𝓡 4) x ≃ₗ[ℝ] TangentSpace (𝓡 4) (e i x),
        (∀ v, L v = mfderiv (𝓡 4) (𝓡 4) (e i) x v) →
        Orientation.map (Fin 4) L (bsign (σ i) (o.orientation x)) = oD.orientation (e i x) := by
  classical
  have hdim : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  let r : Fin 4 ≃ Fin (Module.finrank ℝ E4) := finCongr hdim.symm
  let so : SmoothOrientation (𝓡 4) M :=
    smoothOrientationOfManifoldOrientation (𝓡 4) (reindexMO (𝓡 4) r o)
  have hso : ∀ x, so.val x = Orientation.reindex ℝ E4 r (o.orientation x) := fun x => rfl
  let sσ : ι → SmoothOrientation (𝓡 4) M := fun i =>
    if σ i then so else negSmoothOrientation (𝓡 4) so
  have hsσ : ∀ i x, (sσ i).val x = Orientation.reindex ℝ E4 r (bsign (σ i) (o.orientation x)) := by
    intro i x
    by_cases h : σ i
    · simp only [sσ, h, ↓reduceIte, bsign, hso]
    · simp only [sσ, h, Bool.false_eq_true, ↓reduceIte, bsign, negSmoothOrientation_apply, hso]
      exact (Orientation.reindex_neg (M := E4) r (o.orientation x)).symm
  let T : ι → TopologicalSpace.Opens D := fun i => ⟨(e i).target, (e i).open_target⟩
  let f : ∀ i, T i → M := fun i w => (e i).symm w.val
  -- the inverse patch undoes the patch, both ways
  have hinv : ∀ i x, x ∈ (e i).source → ∀ v : TangentSpace (𝓡 4) x,
      mfderiv (𝓡 4) (𝓡 4) (e i).symm (e i x) (mfderiv (𝓡 4) (𝓡 4) (e i) x v) = v :=
    fun i x hx v => mfderiv_symm_patch e i hx v
  have hinv' : ∀ i (w : D), w ∈ (e i).target → ∀ v : TangentSpace (𝓡 4) w,
      mfderiv (𝓡 4) (𝓡 4) (e i) ((e i).symm w) (mfderiv (𝓡 4) (𝓡 4) (e i).symm w v) = v :=
    fun i w hw v => mfderiv_symm_patch (fun i => (e i).symm) i hw v
  have hmf : ∀ i (w : T i) (v : TangentSpace (𝓡 4) w),
      mfderiv (𝓡 4) (𝓡 4) (f i) w v = mfderiv (𝓡 4) (𝓡 4) (e i).symm w.val v := by
    intro i w v
    have hd1 : MDifferentiableAt (𝓡 4) (𝓡 4) (e i).symm w.val :=
      (e i).symm.mdifferentiableAt (by simp) w.2
    have hd2 : MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : T i → D) w :=
      ((contMDiff_subtype_val (I := 𝓡 4) (U := T i) (n := ∞)) w).mdifferentiableAt (by simp)
    have hc := mfderiv_comp w hd1 hd2
    change mfderiv (𝓡 4) (𝓡 4) ((e i).symm ∘ Subtype.val) w v = _
    rw [hc, DifferentialGeometry.mfderiv_subtype_val]
    rfl
  have hf : ∀ i, ContMDiff (𝓡 4) (𝓡 4) ∞ (f i) := fun i w =>
    ((e i).symm.contMDiffOn.contMDiffAt ((e i).open_target.mem_nhds w.2)).comp w
      ((contMDiff_subtype_val (I := 𝓡 4) (U := T i) (n := ∞)) w)
  have hbij : ∀ i (w : T i), Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (f i) w) := by
    intro i w
    constructor
    · intro u v huv
      rw [hmf, hmf] at huv
      have h := congrArg (mfderiv (𝓡 4) (𝓡 4) (e i) ((e i).symm w.val)) huv
      erw [hinv' i w.val w.2, hinv' i w.val w.2] at h
      exact h
    · intro u
      refine ⟨mfderiv (𝓡 4) (𝓡 4) (e i) ((e i).symm w.val) u, ?_⟩
      erw [hmf]
      have h := hinv i ((e i).symm w.val) ((e i).toPartialEquiv.map_target w.2) u
      have hw : e i ((e i).symm w.val) = w.val := (e i).toPartialEquiv.right_inv w.2
      rw [hw] at h
      exact h
  have hsymmval : ∀ i (w : T i) (v : E4),
      (differentialEquivOfBijective (𝓡 4) (𝓡 4) (f i) (hbij i) w).symm v =
        mfderiv (𝓡 4) (𝓡 4) (e i) ((e i).symm w.val) v := by
    intro i w v
    set d := differentialEquivOfBijective (𝓡 4) (𝓡 4) (f i) (hbij i) w
    have h1 := hinv' i w.val w.2 (d.symm v)
    have h2 : mfderiv (𝓡 4) (𝓡 4) (e i).symm w.val (d.symm v) = v := by
      have h3 : d (d.symm v) = v := d.apply_symm_apply v
      erw [differentialEquivOfBijective_apply, hmf] at h3
      exact h3
    erw [h2] at h1
    exact h1.symm
  let soi : ∀ i, SmoothOrientation (𝓡 4) (T i) := fun i =>
    pullbackSmoothOrientation (𝓡 4) (𝓡 4) (f i) (hf i) (hbij i) (sσ i)
  -- the value of the pulled-back orientation
  have hval : ∀ i (w : T i) x, (e i).symm w.val = x →
      ∀ A : E4 ≃ₗ[ℝ] E4, (∀ v, A v = mfderiv (𝓡 4) (𝓡 4) (e i) x v) →
      (soi i).val w = Orientation.map _ A
        (Orientation.reindex ℝ E4 r (bsign (σ i) (o.orientation x))) := by
    intro i w x hx A hA
    subst hx
    change tangentOrientationEquiv
        (differentialEquivOfBijective (𝓡 4) (𝓡 4) (f i) (hbij i) w).symm.toLinearEquiv
        ((sσ i).val (f i w)) = _
    rw [tangentOrientationEquiv_self, hsσ]
    refine map_congr' (fun v => ?_) _
    change (differentialEquivOfBijective (𝓡 4) (𝓡 4) (f i) (hbij i) w).symm v = A v
    rw [hA]
    exact hsymmval i w v
  have heq : ∀ (i j : ι) (w : D) (hi : w ∈ T i) (hj : w ∈ T j),
      (soi i).val ⟨w, hi⟩ = (soi j).val ⟨w, hj⟩ := by
    intro i j w hi hj
    set x := (e i).symm w with hxdef
    have hx : x ∈ (e i).source := (e i).toPartialEquiv.map_target hi
    have hxw : e i x = w := (e i).toPartialEquiv.right_inv hi
    -- the differentials as linear equivalences
    let Ai : E4 ≃ₗ[ℝ] E4 :=
      (differentialEquivOfBijective (𝓡 4) (𝓡 4) (f i) (hbij i) ⟨w, hi⟩).symm.toLinearEquiv
    let Aj : E4 ≃ₗ[ℝ] E4 :=
      (differentialEquivOfBijective (𝓡 4) (𝓡 4) (f j) (hbij j) ⟨w, hj⟩).symm.toLinearEquiv
    have hAi : ∀ v, Ai v = mfderiv (𝓡 4) (𝓡 4) (e i) x v := fun v => hsymmval i ⟨w, hi⟩ v
    have hAj : ∀ v, Aj v = mfderiv (𝓡 4) (𝓡 4) (e j) ((e j).symm w) v := fun v =>
      hsymmval j ⟨w, hj⟩ v
    rw [hval i ⟨w, hi⟩ x rfl Ai hAi, hval j ⟨w, hj⟩ ((e j).symm w) rfl Aj hAj]
    -- the transition differential
    let L : E4 ≃ₗ[ℝ] E4 := Ai.trans Aj.symm
    have hL : ∀ v, L v = mfderiv (𝓡 4) (𝓡 4) (fun y => (e j).symm (e i y)) x v := by
      intro v
      have hd1 : MDifferentiableAt (𝓡 4) (𝓡 4) (e j).symm (e i x) := by
        rw [hxw]; exact (e j).symm.mdifferentiableAt (by simp) hj
      have hd2 : MDifferentiableAt (𝓡 4) (𝓡 4) (e i) x := (e i).mdifferentiableAt (by simp) hx
      have hc := mfderiv_comp x hd1 hd2
      change Aj.symm (Ai v) = mfderiv (𝓡 4) (𝓡 4) ((e j).symm ∘ (e i)) x v
      erw [hc, LinearEquiv.symm_apply_eq, hAj, hAi]
      change _ = mfderiv (𝓡 4) (𝓡 4) (e j) ((e j).symm w)
        (mfderiv (𝓡 4) (𝓡 4) (e j).symm (e i x) (mfderiv (𝓡 4) (𝓡 4) (e i) x v))
      rw [hxw, hinv' j w hj]
    have h := hτ i j x hx (by rw [hxw]; exact hj) L hL
    have h' : Orientation.map (Fin 4) L (bsign (σ i) (o.orientation x)) =
        bsign (σ j) (o.orientation ((e j).symm w)) := by
      rw [← hxw]; exact h
    have h2 := congrArg (fun y => Orientation.map _ Aj (Orientation.reindex ℝ E4 r y)) h'
    have h3 := reindex_map_comm' r L (bsign (σ i) (o.orientation x))
    have h4 := map_trans' (ι := Fin (Module.finrank ℝ E4)) L Aj
      (Orientation.reindex ℝ E4 r (bsign (σ i) (o.orientation x)))
    have h5 : Orientation.map (Fin (Module.finrank ℝ E4)) (L.trans Aj)
        (Orientation.reindex ℝ E4 r (bsign (σ i) (o.orientation x))) =
        Orientation.map _ Ai (Orientation.reindex ℝ E4 r (bsign (σ i) (o.orientation x))) := by
      refine map_congr' (fun v => ?_) _
      change Aj (Aj.symm (Ai v)) = Ai v
      exact LinearEquiv.apply_symm_apply Aj (Ai v)
    exact (h5.symm.trans (h4.trans (congrArg (Orientation.map _ Aj) h3.symm))).trans h2
  let SO := glueSmoothOrientations (𝓡 4) T soi hcover heq
  obtain ⟨O, hO⟩ := exists_manifoldOrientation_eq_of_smoothOrientation (𝓡 4) SO
  refine ⟨reindexMO (𝓡 4) r.symm O, fun i x hx L hL => ?_⟩
  have hw : e i x ∈ T i := (e i).toPartialEquiv.map_source hx
  have h1 : O.orientation (e i x) = (soi i).val ⟨e i x, hw⟩ := by
    rw [hO]
    exact glueSmoothOrientations_apply (𝓡 4) T soi hcover heq i ⟨e i x, hw⟩
  change Orientation.map (Fin 4) L (bsign (σ i) (o.orientation x)) =
    Orientation.reindex ℝ E4 r.symm (O.orientation (e i x))
  rw [h1, hval i ⟨e i x, hw⟩ x ((e i).toPartialEquiv.left_inv hx) L hL]
  have h2 := reindex_map_comm' r L (bsign (σ i) (o.orientation x))
  have h3 : Orientation.reindex ℝ E4 r.symm (Orientation.reindex ℝ E4 r
      (Orientation.map (Fin 4) L (bsign (σ i) (o.orientation x)))) =
      Orientation.map (Fin 4) L (bsign (σ i) (o.orientation x)) := by
    rw [← Orientation.reindex_symm]
    exact Equiv.symm_apply_apply _ _
  exact h3.symm.trans (congrArg (Orientation.reindex ℝ E4 r.symm) h2)

end Atlas

end NeckDouble

end IndexTheory
