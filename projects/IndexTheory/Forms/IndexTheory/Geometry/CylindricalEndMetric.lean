import IndexTheory.Geometry.CylindricalEnd
import IndexTheory.Geometry.ALEFlatCutoffMetric
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients
import DifferentialGeometry.Geometry.Curvature.Riemann.Basic.Field
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.OpenTarget
import DifferentialGeometry.Topology.Manifold.InverseFunction

/-!
# A metric with a cylindrical end (APS elongation, layer E0b)

* `metricConvexComb g₁ g₂ χ`: the convex combination `χ g₁ + (1 - χ) g₂` of two smooth Riemannian
  metrics for a smooth `χ` with values in `[0, 1]` (a copy, under new names, of DG's
  `Geometry.Metric.Construction.ConvexCombination`, which is not in the worker cache).
* `exists_cylindricalEnd_metric`: if `c : Y × ℝ → U` is a smooth open embedding with invertible
  differential, orientation-preserving on `u ≥ 0` for the time-first orientation, whose end
  `c(Y × (0, ∞))` has compact complement and whose far parts `c(Y × [T, ∞))` are closed, then for
  every metric `g₀` on `U` there is a metric `g` and a `CylindricalEnd U Y g o h oY` with
  underlying map `c` (so `c` is an isometry from `h + du²` on `u ≥ 0`), and `g = g₀` off
  `c(Y × [-1, ∞))`. Construction: on the image of `c` take `χ(u) (c⁻¹)^*(h + du²) + (1 - χ(u)) g₀`
  with `χ(u) = smoothTransition (u + 1)`, and glue with `g₀` (`exists_finiteGlueMetric`).
-/

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set ContinuousLinearMap Bornology
open scoped Manifold Topology ContDiff

namespace IndexTheory

open DifferentialGeometry DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace MetricConvexAux

private def convexCombForm (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  χ x • g₁.inner x + (1 - χ x) • g₂.inner x

omit [FiniteDimensional ℝ E] in
private lemma convexCombForm_apply (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    convexCombForm (I := I) g₁ g₂ χ x v w =
      χ x • g₁.inner x v w + (1 - χ x) • g₂.inner x v w := by
  simp [convexCombForm, add_apply, smul_apply]

omit [FiniteDimensional ℝ E] in
private lemma convexCombForm_symm (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (x : M) (v w : TangentSpace I x) :
    convexCombForm (I := I) g₁ g₂ χ x v w = convexCombForm (I := I) g₁ g₂ χ x w v := by
  rw [convexCombForm_apply, convexCombForm_apply, g₁.symm x v w, g₂.symm x v w]

omit [FiniteDimensional ℝ E] in
private lemma convexCombForm_pos (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < convexCombForm (I := I) g₁ g₂ χ x v v := by
  rw [convexCombForm_apply]
  simp only [smul_eq_mul]
  have h1 := g₁.pos x v hv
  have h2 := g₂.pos x v hv
  have ha : 0 ≤ χ x := (hχ01 x).1
  have hb : 0 ≤ 1 - χ x := by linarith [(hχ01 x).2]
  rcases lt_or_eq_of_le ha with ha' | ha'
  · have hb1 : 0 < χ x * g₁.inner x v v := mul_pos ha' h1
    have hb2 : 0 ≤ (1 - χ x) * g₂.inner x v v := mul_nonneg hb h2.le
    positivity
  · rw [← ha']
    have hb1 : (1 : ℝ) - 0 = 1 := by ring
    rw [hb1]
    simpa using h2

private lemma frameVec_contMDiffAt (x₀ : M) (i : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E y (frameVec (I := I) x₀ i y)) x := by
  set e := trivializationAt E (TangentSpace I) x₀ with he
  set b := Module.finBasis ℝ E with hb
  have hfr : frameVec (I := I) x₀ i =ᶠ[𝓝 x] e.localFrame b i := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change (e.symmL ℝ y) (b i) = e.localFrame b i y
    rw [Bundle.Trivialization.localFrame, dite_eq_left hy]
    rw [Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      Bundle.Trivialization.linearEquivAt_symm_apply]
    exact e.symmL_apply hy (b i)
  refine (contMDiffAt_localFrame_of_mem (I := I) (n := (∞ : WithTop ℕ∞)) (e := e) (b := b)
    (i := i) hx).congr_of_eventuallyEq ?_
  exact hfr.mono (fun y hy => congrArg (TotalSpace.mk' E y) hy)

private lemma convexCombForm_coeff_contMDiffOn (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => convexCombForm (I := I) g₁ g₂ χ x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  have hrw : (fun x => convexCombForm (I := I) g₁ g₂ χ x
        (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x))
      = (fun x => χ x * g₁.inner x (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x)
          + (1 - χ x) * g₂.inner x (frameVec (I := I) x₀ i x) (frameVec (I := I) x₀ j x)) := by
    funext x
    rw [convexCombForm_apply]
    simp [smul_eq_mul]
  rw [hrw]
  intro x hx
  have hfri := frameVec_contMDiffAt (I := I) x₀ i hx
  have hfrj := frameVec_contMDiffAt (I := I) x₀ j hx
  have hg1 :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g₁.inner y (frameVec (I := I) x₀ i y) (frameVec (I := I) x₀ j y)) x :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g₁ hfri hfrj le_rfl
  have hg2 :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y : M => g₂.inner y (frameVec (I := I) x₀ i y) (frameVec (I := I) x₀ j y)) x :=
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.metric_inner_contMDiffAt
      (I := I) g₂ hfri hfrj le_rfl
  have hχx : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ χ x := hχ x
  have hχ1x : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : M => 1 - χ y) x :=
    contMDiffAt_const.sub hχx
  exact ((hχx.mul hg1).add (hχ1x.mul hg2)).contMDiffWithinAt

end MetricConvexAux

open MetricConvexAux

noncomputable def metricConvexComb
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) :
    SmoothRiemannianMetric I M :=
  (smoothMetric_of_localCoeff (I := I) (convexCombForm (I := I) g₁ g₂ χ)
    (fun x v w => convexCombForm_symm (I := I) g₁ g₂ χ x v w)
    (fun x v hv => convexCombForm_pos (I := I) g₁ g₂ χ hχ01 x v hv)
    (fun x₀ i j => convexCombForm_coeff_contMDiffOn (I := I) g₁ g₂ χ hχ x₀ i j)).choose

theorem metricConvexComb_inner
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (x : M) (v w : TangentSpace I x) :
    (metricConvexComb g₁ g₂ χ hχ hχ01).inner x v w =
      χ x • g₁.inner x v w + (1 - χ x) • g₂.inner x v w := by
  rw [show (metricConvexComb g₁ g₂ χ hχ hχ01).inner x v w
        = convexCombForm (I := I) g₁ g₂ χ x v w from
      (smoothMetric_of_localCoeff (I := I) (convexCombForm (I := I) g₁ g₂ χ)
        (fun x v w => convexCombForm_symm (I := I) g₁ g₂ χ x v w)
        (fun x v hv => convexCombForm_pos (I := I) g₁ g₂ χ hχ01 x v hv)
        (fun x₀ i j => convexCombForm_coeff_contMDiffOn
          (I := I) g₁ g₂ χ hχ x₀ i j)).choose_spec x v w]
  exact convexCombForm_apply (I := I) g₁ g₂ χ x v w


theorem metricConvexComb_eq_left_on
    (g₁ g₂ : SmoothRiemannianMetric I M) (χ : M → ℝ)
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (V : Set M) (hV : ∀ x ∈ V, χ x = 1) (x : M) (hx : x ∈ V) (v w : TangentSpace I x) :
    (metricConvexComb g₁ g₂ χ hχ hχ01).inner x v w = g₁.inner x v w := by
  rw [metricConvexComb_inner, hV x hx]
  simp

end IndexTheory

namespace IndexTheory

open DifferentialGeometry Set

section EndMetric

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **E0b: a metric with a cylindrical end.** Let `c : Y × ℝ → U` be a smooth open embedding with
invertible differential, orientation-preserving on `u ≥ 0` (for the time-first orientation), whose
end `c(Y × (0, ∞))` has compact complement and whose far parts `c(Y × [T, ∞))` are closed. Then for
every metric `g₀` on `U` there is a metric `g` for which `c` is a cylindrical end (an isometry from
`h + du²` on `u ≥ 0`), and `g = g₀` off `c(Y × [-1, ∞))`. -/
theorem exists_cylindricalEnd_metric
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4)
    (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
    (c : Y × ℝ → U)
    (hc : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ c)
    (hemb : Topology.IsOpenEmbedding c)
    (dc : ∀ p : Y × ℝ, TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p ≃L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (c p))
    (hdc : ∀ p v, dc p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c p v)
    (hor : ∀ p : Y × ℝ, 0 ≤ p.2 →
      Orientation.map (Fin 4) (dc p).toLinearEquiv
        ((timeFirstOrientation h oY).orientation p) = o.orientation (c p))
    (hcpt : IsCompact (c '' {p | 0 < p.2})ᶜ)
    (hcl : ∀ T : ℝ, IsClosed (c '' {p | T ≤ p.2})) :
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U,
      ∃ C : CylindricalEnd U Y g o h oY, C.toFun = c ∧
        ∀ x, x ∉ c '' {p | -1 ≤ p.2} → g.inner x = g₀.inner x := by
  classical
  have hloc : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ c := by
    intro p
    refine DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_univ (mem_univ p) hc.contMDiffOn ⟨dc p, ?_⟩
    ext v
    exact hdc p v
  let d := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage c hloc hemb.injective
  let gcyl : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) hloc.image :=
    Diffeomorph.pullbackMetricCross (Collar.productMetric h) d.symm
  let χ : hloc.image → ℝ := fun x => Real.smoothTransition ((d.symm x).2 + 1)
  have hχ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ χ :=
    (Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
      ((contMDiff_snd.comp d.symm.contMDiff).add contMDiff_const)
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let gW := metricConvexComb gcyl (g₀.restrictOpen hloc.image) χ hχ hχ01
  have hsub : c '' {p | -1 ≤ p.2} ⊆ (hloc.image : Set U) := by
    rintro _ ⟨p, -, rfl⟩
    show c p ∈ (hloc.image).1
    rw [hloc.image_coe]
    exact ⟨p, rfl⟩
  have hagree : ∀ (x : hloc.image), (x : U) ∉ c '' {p | -1 ≤ p.2} →
      ∀ v w, gW.inner x v w = g₀.inner x v w := by
    intro x hx v w
    have hu : (d.symm x).2 + 1 ≤ 0 := by
      by_contra hn
      apply hx
      refine ⟨d.symm x, ?_, DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage_symm_apply
        c hloc hemb.injective x⟩
      show -1 ≤ (d.symm x).2
      linarith [not_le.mp hn]
    have h0 : χ x = 0 := Real.smoothTransition.zero_of_nonpos hu
    rw [metricConvexComb_inner, h0, zero_smul, zero_add, sub_zero, one_smul,
      SmoothRiemannianMetric.restrictOpen_inner]
  obtain ⟨G, hG1, hG2⟩ := exists_finiteGlueMetric (J := Unit) g₀ (fun _ => hloc.image)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => gW)
    (fun _ => c '' {p | -1 ≤ p.2}) (fun _ => hcl (-1)) (fun _ => hsub) (fun _ => hagree)
  have hkey : ∀ (p : Y × ℝ) (v : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) d.symm (d p) (dc p v) = v := by
    intro p v
    have h1 : dc p v = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) d p v := by
      rw [hdc, ← DifferentialGeometry.mfderiv_subtypeVal_comp]
      rfl
    have hcomp := mfderiv_comp p (d.symm.contMDiff.mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiableAt (by simp))
    have hid : (d.symm ∘ d : Y × ℝ → Y × ℝ) = id := funext fun q => d.symm_apply_apply q
    rw [hid, mfderiv_id] at hcomp
    rw [h1]
    exact (congrArg (fun L => L v) hcomp).symm
  refine ⟨G, ⟨c, hc, hemb, dc, hdc, ?_, hor, hcpt, hcl⟩, rfl, fun x hx => hG2 x fun _ => hx⟩
  intro p hp v w
  have h1 : G.inner (c p) = gW.inner (d p) := hG1 () (d p)
  have hχ1 : χ (d p) = 1 := by
    show Real.smoothTransition ((d.symm (d p)).2 + 1) = 1
    rw [d.symm_apply_apply]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [h1]
  refine (metricConvexComb_inner gcyl (g₀.restrictOpen hloc.image) χ hχ hχ01 (d p) (dc p v)
    (dc p w)).trans ?_
  rw [hχ1, one_smul, sub_self, zero_smul, add_zero]
  refine (Diffeomorph.pullbackMetricCross_inner (Collar.productMetric h) d.symm (d p) (dc p v)
    (dc p w)).trans ?_
  exact (congrArg₂ (fun a b => (Collar.productMetric h).inner (d.symm (d p)) a b) (hkey p v)
    (hkey p w)).trans
    (congrArg (fun q : Y × ℝ => (Collar.productMetric h).inner q v w) (d.symm_apply_apply p))

end EndMetric

end IndexTheory
