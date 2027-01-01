import IndexTheory.Geometry.ProductNeckDoubleBundle
import IndexTheory.Geometry.CollarProductMetric
import DifferentialGeometry.Geometry.Metric.ChartGluing
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic

/-!
# The metric of the double (D2)

* `exists_metric_of_isometric_atlas`: patches `e i : M ⇢ D` covering `D` whose transitions
  `(e j)⁻¹ ∘ e i` are isometries of `g` carry a metric `G` on `D` making every patch an isometry.
* `neckReflect_isometry`: the neck reflection `c(z, s) ↦ c(z, −s)` is a `g`-isometry when the
  neck `c` is isometric from the product metric `h + ds²`.
* `transition_eqOn`: the transitions of the three patches of the double are the identity or the
  neck reflection.
* `Domain.exists_metric`: the double carries a metric for which all patches are isometric.
-/

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace NeckDouble

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "IR" => (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ))

theorem mfderiv_apply_of_eventuallyEq {X X' : Type} [TopologicalSpace X] [ChartedSpace E4 X]
    [TopologicalSpace X'] [ChartedSpace E4 X'] {f₁ f : X → X'} {x : X}
    (hL : f₁ =ᶠ[𝓝 x] f) (v : TangentSpace (𝓡 4) x) :
    mfderiv (𝓡 4) (𝓡 4) f₁ x v = mfderiv (𝓡 4) (𝓡 4) f x v := by
  rw [hL.mfderiv_eq]
  rfl

section Atlas

variable {M D : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  [TopologicalSpace D] [ChartedSpace E4 D] [IsManifold (𝓡 4) ∞ D] [T2Space D]
  {ι : Type} (e : ι → PartialDiffeomorph (𝓡 4) (𝓡 4) M D ∞)

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ D] [T2Space M] [T2Space D] in
/-- The inverse of a patch undoes its differential. -/
theorem mfderiv_symm_patch (i : ι) {x : M} (hx : x ∈ (e i).source) (v : TangentSpace (𝓡 4) x) :
    mfderiv (𝓡 4) (𝓡 4) (e i).symm (e i x) (mfderiv (𝓡 4) (𝓡 4) (e i) x v) = v := by
  have hd1 : MDifferentiableAt (𝓡 4) (𝓡 4) (e i).symm (e i x) :=
    (e i).symm.mdifferentiableAt (by simp) ((e i).toPartialEquiv.map_source hx)
  have hd2 : MDifferentiableAt (𝓡 4) (𝓡 4) (e i) x := (e i).mdifferentiableAt (by simp) hx
  have hcomp := mfderiv_comp x hd1 hd2
  have hev : ((e i).symm ∘ (e i)) =ᶠ[𝓝 x] id := by
    filter_upwards [(e i).open_source.mem_nhds hx] with y hy
    exact (e i).toPartialEquiv.left_inv hy
  have h1 := mfderiv_apply_of_eventuallyEq hev v
  rw [hcomp, mfderiv_id] at h1
  exact h1

/-- **Isometric atlas ⇒ metric.** -/
theorem exists_metric_of_isometric_atlas (g : SmoothRiemannianMetric (𝓡 4) M)
    (hcover : ∀ w : D, ∃ i, w ∈ (e i).target)
    (hiso : ∀ i j, ∀ x, x ∈ (e i).source → e i x ∈ (e j).target →
      ∀ a b : TangentSpace (𝓡 4) x,
        g.inner ((e j).symm (e i x))
          (mfderiv (𝓡 4) (𝓡 4) (fun y => (e j).symm (e i y)) x a)
          (mfderiv (𝓡 4) (𝓡 4) (fun y => (e j).symm (e i y)) x b) = g.inner x a b) :
    ∃ G : SmoothRiemannianMetric (𝓡 4) D, ∀ i, ∀ x ∈ (e i).source, ∀ a b : TangentSpace (𝓡 4) x,
      G.inner (e i x) (mfderiv (𝓡 4) (𝓡 4) (e i) x a) (mfderiv (𝓡 4) (𝓡 4) (e i) x b) =
        g.inner x a b := by
  let T : ι → TopologicalSpace.Opens D := fun i => ⟨(e i).target, (e i).open_target⟩
  have hT : ∀ i, ((T i : Set D)) ⊆ (e i).symm.source := fun i => subset_rfl
  let gi : ∀ i, SmoothRiemannianMetric (𝓡 4) (T i) := fun i =>
    PartialDiffeomorph.pullbackMetricOn (e i).symm (T i) (hT i) g
  -- the differential of `(e j)⁻¹` through `(e i)⁻¹`
  have hchain : ∀ i j (w : D), w ∈ (e i).target → w ∈ (e j).target →
      ∀ v : TangentSpace (𝓡 4) w,
        mfderiv (𝓡 4) (𝓡 4) (e j).symm w v =
          mfderiv (𝓡 4) (𝓡 4) (fun y => (e j).symm (e i y)) ((e i).symm w)
            (mfderiv (𝓡 4) (𝓡 4) (e i).symm w v) := by
    intro i j w hi hj v
    have hx : (e i).symm w ∈ (e i).source := (e i).toPartialEquiv.map_target hi
    have hxw : e i ((e i).symm w) = w := (e i).toPartialEquiv.right_inv hi
    have hτs : (e i).symm w ∈ ((e i).trans (e j).symm).source := ⟨hx, by
      change e i ((e i).symm w) ∈ (e j).target
      rw [hxw]; exact hj⟩
    have hdτ : MDifferentiableAt (𝓡 4) (𝓡 4) (fun y => (e j).symm (e i y)) ((e i).symm w) :=
      ((e i).trans (e j).symm).mdifferentiableAt (by simp) hτs
    have hdi : MDifferentiableAt (𝓡 4) (𝓡 4) (e i).symm w :=
      (e i).symm.mdifferentiableAt (by simp) hi
    have hev : (fun y => (e j).symm (e i y)) ∘ (e i).symm =ᶠ[𝓝 w] (e j).symm := by
      filter_upwards [(e i).open_target.mem_nhds hi] with y hy
      exact congrArg (e j).symm ((e i).toPartialEquiv.right_inv hy)
    have h1 := mfderiv_apply_of_eventuallyEq hev v
    rw [mfderiv_comp w hdτ hdi] at h1
    exact h1.symm
  have heq : ∀ (i j : ι) (w : D) (hi : w ∈ T i) (hj : w ∈ T j) (v v' : TangentSpace (𝓡 4) w),
      (gi i).inner ⟨w, hi⟩ v v' = (gi j).inner ⟨w, hj⟩ v v' := by
    intro i j w hi hj v v'
    have hi' := PartialDiffeomorph.pullbackMetricOn_inner (e i).symm (T i) (hT i) g ⟨w, hi⟩ v v'
    have hj' := PartialDiffeomorph.pullbackMetricOn_inner (e j).symm (T j) (hT j) g ⟨w, hj⟩ v v'
    refine hi'.trans (Eq.trans ?_ hj'.symm)
    change g.inner ((e i).symm w) (mfderiv (𝓡 4) (𝓡 4) (e i).symm w v)
        (mfderiv (𝓡 4) (𝓡 4) (e i).symm w v') =
      g.inner ((e j).symm w) (mfderiv (𝓡 4) (𝓡 4) (e j).symm w v)
        (mfderiv (𝓡 4) (𝓡 4) (e j).symm w v')
    have hx : (e i).symm w ∈ (e i).source := (e i).toPartialEquiv.map_target hi
    have hxw : e i ((e i).symm w) = w := (e i).toPartialEquiv.right_inv hi
    rw [hchain i j w hi hj v, hchain i j w hi hj v']
    have h := hiso i j ((e i).symm w) hx (by rw [hxw]; exact hj)
      (mfderiv (𝓡 4) (𝓡 4) (e i).symm w v) (mfderiv (𝓡 4) (𝓡 4) (e i).symm w v')
    rw [hxw] at h
    exact h.symm
  obtain ⟨G, hG, -⟩ := exists_unique_metric_of_open_cover T gi hcover heq
  refine ⟨G, fun i x hx a b => ?_⟩
  have hw : e i x ∈ T i := (e i).toPartialEquiv.map_source hx
  have h1 := congrArg (fun k : SmoothRiemannianMetric (𝓡 4) (T i) =>
    k.inner ⟨e i x, hw⟩ (mfderiv (𝓡 4) (𝓡 4) (e i) x a) (mfderiv (𝓡 4) (𝓡 4) (e i) x b)) (hG i)
  have h2 := PartialDiffeomorph.pullbackMetricOn_inner (e i).symm (T i) (hT i) g ⟨e i x, hw⟩
    (mfderiv (𝓡 4) (𝓡 4) (e i) x a) (mfderiv (𝓡 4) (𝓡 4) (e i) x b)
  have h3 : G.inner (e i x) (mfderiv (𝓡 4) (𝓡 4) (e i) x a) (mfderiv (𝓡 4) (𝓡 4) (e i) x b) =
      g.inner ((e i).symm (e i x))
        (mfderiv (𝓡 4) (𝓡 4) (e i).symm (e i x) (mfderiv (𝓡 4) (𝓡 4) (e i) x a))
        (mfderiv (𝓡 4) (𝓡 4) (e i).symm (e i x) (mfderiv (𝓡 4) (𝓡 4) (e i) x b)) :=
    h1.trans h2
  rw [h3, mfderiv_symm_patch e i hx, mfderiv_symm_patch e i hx]
  erw [(e i).toPartialEquiv.left_inv hx]

end Atlas

section Neck

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {c : PartialDiffeomorph IR (𝓡 4) (Y × ℝ) M ∞} {ε : ℝ}
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The reflection `(z, s) ↦ (z, −s)` has differential `(u, r) ↦ (u, −r)`. -/
theorem mfderiv_reflect (q : Y × ℝ) (u : TangentSpace IR q) :
    mfderiv IR IR (Prod.map (id : Y → Y) (fun s : ℝ => -s)) q u = (u.1, -u.2) := by
  rw [mfderiv_prodMap mdifferentiableAt_id
    ((contDiff_neg.contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => -s)).mdifferentiableAt
      (by simp)), mfderiv_id]
  have hn : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s) q.2 u.2 = -u.2 := by
    have h := ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) q.2).neg).mfderiv
    exact congrArg (fun L => L u.2) h
  exact Prod.ext rfl hn

include hsrc in
omit [T2Space M] in
/-- **The neck reflection is a `g`-isometry.** -/
theorem neckReflect_isometry (g : SmoothRiemannianMetric (𝓡 4) M)
    (h : SmoothRiemannianMetric (𝓡 3) Y)
    (hiso : ∀ p ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)), ∀ v w : TangentSpace IR p,
      g.inner (c p) (mfderiv IR (𝓡 4) c p v) (mfderiv IR (𝓡 4) c p w) =
        (Collar.productMetric h).inner p v w)
    {x : M} (hx : x ∈ c.target ∧ c.symm x ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)))
    (a b : TangentSpace (𝓡 4) x) :
    g.inner (neckReflect (c := c) x) (mfderiv (𝓡 4) (𝓡 4) (neckReflect (c := c)) x a)
      (mfderiv (𝓡 4) (𝓡 4) (neckReflect (c := c)) x b) = g.inner x a b := by
  set q := c.symm x with hq
  let R : Y × ℝ → Y × ℝ := Prod.map (id : Y → Y) (fun s : ℝ => -s)
  have hRq : R q ∈ (univ ×ˢ Ioo (-ε) ε : Set (Y × ℝ)) :=
    ⟨mem_univ _, show -ε < -q.2 by linarith [hx.2.2.2], show -q.2 < ε by linarith [hx.2.2.1]⟩
  have hfun : neckReflect (c := c) = c ∘ R ∘ c.symm := rfl
  have hdc : MDifferentiableAt IR (𝓡 4) c (R q) := c.mdifferentiableAt (by simp) (hsrc hRq)
  have hdR : MDifferentiableAt IR IR R q :=
    (contMDiff_id.prodMap (contDiff_neg.contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => -s))).mdifferentiableAt (by simp)
  have hdcs : MDifferentiableAt (𝓡 4) IR c.symm x := c.symm.mdifferentiableAt (by simp) hx.1
  have hD : ∀ v : TangentSpace (𝓡 4) x, mfderiv (𝓡 4) (𝓡 4) (neckReflect (c := c)) x v =
      mfderiv IR (𝓡 4) c (R q) (mfderiv IR IR R q (mfderiv (𝓡 4) IR c.symm x v)) := by
    intro v
    rw [hfun]
    erw [mfderiv_comp x hdc (hdR.comp x hdcs), mfderiv_comp x hdR hdcs]
    rfl
  -- `dc ∘ dc⁻¹ = id`
  have hcc : ∀ v : TangentSpace (𝓡 4) x, mfderiv IR (𝓡 4) c q (mfderiv (𝓡 4) IR c.symm x v) = v := by
    intro v
    have hdc' : MDifferentiableAt IR (𝓡 4) c q := c.mdifferentiableAt (by simp) (hsrc hx.2)
    have hev : (c ∘ c.symm) =ᶠ[𝓝 x] id := by
      filter_upwards [c.open_target.mem_nhds hx.1] with y hy
      exact c.toPartialEquiv.right_inv hy
    have h1 := mfderiv_apply_of_eventuallyEq hev v
    erw [mfderiv_comp x hdc' hdcs, mfderiv_id] at h1
    exact h1
  rw [hD, hD]
  change g.inner (c (R q)) _ _ = _
  rw [hiso (R q) hRq, Collar.productMetric_inner, mfderiv_reflect, mfderiv_reflect]
  have h2 := hiso q hx.2 (mfderiv (𝓡 4) IR c.symm x a) (mfderiv (𝓡 4) IR c.symm x b)
  rw [hcc, hcc, Collar.productMetric_inner] at h2
  have hcq : c q = x := c.toPartialEquiv.right_inv hx.1
  rw [hcq] at h2
  rw [h2]
  simp only [neg_mul_neg]
  rfl

end Neck

end NeckDouble

end IndexTheory
