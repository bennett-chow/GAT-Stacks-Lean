/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGradientActionOrthogonal
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Topology.Morse.CriticalPoint

/-! # The genuine zero-level product of the complete signed action -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

attribute [local instance] DifferentialGeometry.seminormedAddCommGroupTangentSpace
  DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private theorem real_product_distance_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
    (h : SmoothRiemannianMetric J N) (y z : N) (a c : ℝ) :
    let d := riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) (y,a) (z,c)
    riemannianEDistOf h y z ≤ d ∧ ENNReal.ofReal |a-c| ≤ d ∧
      d ≤ riemannianEDistOf h y z + ENNReal.ofReal |a-c| := by
  intro d
  have eucl (r q : ℝ) : riemannianEDistOf (euclideanMetric (E := ℝ)) r q =
      ENNReal.ofReal |r-q| := by
    have hm : euclideanMetric (E := ℝ) = Geometry.standardEuclideanMetric ℝ := rfl
    rw [hm, Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq]
  have first := riemannianEDistOf_fst_le_prod h (euclideanMetric (E := ℝ)) (y,a) (z,c)
  have second := riemannianEDistOf_snd_le_prod h (euclideanMetric (E := ℝ)) (y,a) (z,c)
  rw [eucl] at second
  have upper := riemannianEDistOf_triangle (h.prod (euclideanMetric (E := ℝ)))
    (y,a) (z,a) (z,c)
  rw [riemannianEDistOf_prod_left, riemannianEDistOf_prod_right, eucl] at upper
  exact ⟨first,second,upper⟩

/-- A complete unit affine-gradient action gives the actual orthogonal
product with its zero level. No completeness or simple connectivity of the
open Riemannian manifold or of its transverse factor is assumed. -/
theorem exists_zero_level_metric_product_of_complete_gradient_action
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (hd : Module.finrank ℝ E = m + 1)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (b : M → ℝ) (sb : ContMDiff I 𝓘(ℝ) ∞ b)
    (φ : ℝ → M → M) (sφ : ContMDiff (𝓘(ℝ).prod I) I ∞ (Function.uncurry φ))
    (atZero : ∀ x, φ 0 x = x) (add : ∀ a c x, φ a (φ c x) = φ (a + c) x)
    (curves : ∀ x, IsMIntegralCurve (fun a => φ a x) (gradientFun g b))
    (height : ∀ a x, b (φ a x) = b x + a)
    (unit : ∀ x, normGradSqFun g b x = 1) (hess : ∀ x, hessTensorAt g b x = 0) :
    let N := LevelSetSpace (M := M) b 0
    ∃ cs : ChartedSpace (MorseModel m) N,
      let _ := cs
      ∃ sm : IsManifold 𝓘(ℝ, MorseModel m) ∞ N,
        let _ := sm
        ∃ h : SmoothRiemannianMetric 𝓘(ℝ, MorseModel m) N,
          ∃ F : (N × ℝ) ≃ₘ⟮(𝓘(ℝ, MorseModel m)).prod 𝓘(ℝ), I⟯ M,
            (∀ (y : N) (a : ℝ), F (y,a) = φ a y.val) ∧
            (∀ x, (F.symm x).2 = b x) ∧
            Diffeomorph.pullbackMetricCross g F = h.prod (euclideanMetric (E := ℝ)) ∧
            (∀ (y z : N), riemannianEDistOf h y z = riemannianEDistOf g y.val z.val) ∧
            (∀ (y z : N) (a c : ℝ), riemannianEDistOf g (φ a y.val) (φ c z.val) =
              riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) (y,a) (z,c)) ∧
            ∀ (y z : N) (a c : ℝ),
              let d := riemannianEDistOf g (φ a y.val) (φ c z.val)
              riemannianEDistOf g y.val z.val ≤ d ∧ ENNReal.ofReal |a-c| ≤ d ∧
                d ≤ riemannianEDistOf g y.val z.val + ENNReal.ofReal |a-c| := by
  intro N
  have regular (x : M) (_ : b x = 0) : ¬ IsCriticalPointAt I b x := by
    intro crit
    unfold IsCriticalPointAt at crit
    have hz := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (gradientFun g b x)) crit
    change mvfderiv I b x (gradientFun g b x) = 0 at hz
    have hi := inner_gradientFun g b x (gradientFun g b x)
    change normGradSqFun g b x = mvfderiv I b x (gradientFun g b x) at hi
    rw [unit x,hz] at hi
    norm_num at hi
  let e : E ≃L[ℝ] MorseModel (m + 1) := ContinuousLinearEquiv.ofFinrankEq
    (by simpa only [MorseModel, Module.finrank_fin_fun] using hd)
  let K := I.transContinuousLinearEquiv e
  let _ : K.Boundaryless := by
    constructor
    change Set.range (I.transContinuousLinearEquiv e) = Set.univ
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ, Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  let _ : IsManifold K ∞ M := by dsimp only [K]; infer_instance
  have sbK : ContMDiff K 𝓘(ℝ) ∞ b :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I := I) (e := e)).2 sb
  have regularK (x : M) (hx : b x = 0) : ¬ IsCriticalPointAt K b x := by
    intro hc
    exact regular x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff I e b x).1 hc)
  let cs := manifoldLevelSetChartedSpace K b 0 sbK regularK
  let _ := cs
  let sm := manifoldLevelSetIsManifold K b 0 sbK regularK
  let _ := sm
  let J := 𝓘(ℝ, MorseModel m)
  let inclusion : N → M := fun y => y.val
  have siK : ContMDiff J K ∞ inclusion := contMDiff_levelSetInclusion K b 0 sbK regularK
  have si : ContMDiff J I ∞ inclusion :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right
      (I := I) (e := e)).1 siK
  let forward : N × ℝ → M := fun p => φ p.2 p.1.val
  let base : M → M := fun x => φ (-b x) x
  have baseLevel (x : M) : b (base x) = 0 := by
    dsimp only [base]
    rw [height]
    ring
  let backward : M → N × ℝ := fun x => (⟨base x,baseLevel x⟩,b x)
  have left (p : N × ℝ) : backward (forward p) = p := by
    apply Prod.ext
    · apply Subtype.ext
      change φ (-b (φ p.2 p.1.val)) (φ p.2 p.1.val) = p.1.val
      rw [height,p.1.property,zero_add,add,neg_add_cancel,atZero]
    · change b (φ p.2 p.1.val) = p.2
      rw [height,p.1.property,zero_add]
  have right (x : M) : forward (backward x) = x := by
    change φ (b x) (φ (-b x) x) = x
    rw [add,add_neg_cancel,atZero]
  have sf : ContMDiff (J.prod 𝓘(ℝ)) I ∞ forward :=
    sφ.comp (contMDiff_snd.prodMk (si.comp contMDiff_fst))
  have sbase : ContMDiff I I ∞ base := sφ.comp (sb.neg.prodMk contMDiff_id)
  have sbaseK : ContMDiff I K ∞ base :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right
      (I := I) (e := e)).2 sbase
  have sback : ContMDiff I (J.prod 𝓘(ℝ)) ∞ backward :=
    (contMDiff_levelSet_factor K b 0 sbK regularK base sbaseK baseLevel).prodMk sb
  let F : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), I⟯ M :=
    { toEquiv := ⟨forward,backward,left,right⟩
      contMDiff_toFun := sf
      contMDiff_invFun := sback }
  let G := Diffeomorph.pullbackMetricCross g F
  let h := G.sliceFst 0
  have formula (y : N) (a r q : ℝ) (v z : TangentSpace J y) :
      G.inner (y,a) (v,r) (z,q) =
        g.inner y.val (mfderiv J I inclusion y v) (mfderiv J I inclusion y z) + r*q := by
    have hp := Diffeomorph.pullbackMetricCross_inner g F (y,a) (v,r) (z,q)
    refine hp.trans ?_
    exact gradient_action_zero_level_product_inner g b sb φ sφ atZero curves height unit hess
      inclusion si (fun y => y.property) y a r q v z
  have product : G = h.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro p V W
    rcases p with ⟨y,a⟩
    have hh (v z : TangentSpace J y) : h.inner y v z =
        g.inner y.val (mfderiv J I inclusion y v) (mfderiv J I inclusion y z) := by
      have hs := SmoothRiemannianMetric.sliceFst_inner G (0 : ℝ) y v z
      have hf := formula y 0 0 0 v z
      exact hs.trans (hf.trans (by ring))
    have he (r q : ℝ) : (euclideanMetric (E := ℝ)).inner a r q = r*q := by
      have hc : inner ℝ r q = r*q := by
        change q*r = r*q
        exact mul_comm q r
      exact (euclideanMetric_inner a r q).trans hc
    have hp := SmoothRiemannianMetric.prod_inner h (euclideanMetric (E := ℝ)) (y,a) V W
    have hf := formula y a V.2 W.2 V.1 W.1
    exact hf.trans ((congrArg₂ (fun r q : ℝ => r+q) (hh V.1 W.1) (he V.2 W.2)).symm.trans
      hp.symm)
  have distance (y z : N) (a c : ℝ) :
      riemannianEDistOf g (φ a y.val) (φ c z.val) =
        riemannianEDistOf (h.prod (euclideanMetric (E := ℝ))) (y,a) (z,c) := by
    have hd := riemannianEDistOf_pullbackMetricCross g F (y,a) (z,c)
    have hg : riemannianEDistOf G (y,a) (z,c) =
        riemannianEDistOf g (φ a y.val) (φ c z.val) := hd
    rw [product] at hg
    exact hg.symm
  have baseDistance (y z : N) :
      riemannianEDistOf h y z = riemannianEDistOf g y.val z.val := by
    have hd := distance y z 0 0
    rw [atZero,atZero,riemannianEDistOf_prod_left] at hd
    exact hd.symm
  refine ⟨cs,sm,h,F,fun _ _ => rfl,fun _ => rfl,product,baseDistance,distance,?_⟩
  intro y z a c
  dsimp only
  rw [← baseDistance y z,distance]
  exact real_product_distance_bounds h y z a c

end RicciFlow.VolumeDichotomy
