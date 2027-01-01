import RicciFlow.VolumeDichotomy.HorizontalCurvatureJets
import DifferentialGeometry.Geometry.Connection.NormalSection
import DifferentialGeometry.Geometry.Metric.Evaluation

/-! Local orthonormal frames with prescribed metric-normal first jets. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Bundle Manifold ContDiff InnerProductSpace Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Ambient metric-normal frames are orthonormal on an open neighborhood,
with prescribed orthonormal values and zero full covariant first jet. -/
theorem exists_metric_orthonormal_normal_sections [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) {k : ℕ}
    (b : Fin k → TangentSpace I x)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ e : Fin k → SmoothTangentField (I := I) (M := M),
        (∀ y ∈ U, ∀ i j, g.inner y (e i y) (e j y) = if i = j then 1 else 0) ∧
        (∀ i, e i x = b i) ∧ ∀ i, metricCov g (fun y => e i y) x = 0 := by
  let cov₀ := LeviCivita g
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hON : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  let cov : CovariantDerivative I E (TangentSpace I : M → Type _) :=
    ⟨cov₀.toFun, cov₀.isCovariantDerivativeOnUniv⟩
  let nr : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := fun _ => inferInstance
  let ip : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := fun _ => inferInstance
  have hcompat : @CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I) _ nr ip _ cov _ _ _ _ := by
    apply (@CovariantDerivative.isMetricCompatible_iff E _ _ H _ I M _ _ E _ _
      (TangentSpace I) _ nr ip _ cov _ _ _ _ _).mpr
    intro y X σ τ _hX hσ hτ
    exact (LeviCivita_isMetricCompatible g).apply hσ hτ (X y)
  obtain ⟨U, hU, hxU, e, he, hex, hDe⟩ :=
    @exists_orthonormal_normal_sections E _ _ _ H _ I M _ _ _ _ E _ _ _
      (TangentSpace I) nr ip _ _ _ _ _ cov hcompat x k b hON
  exact ⟨U, hU, hxU, e, fun y hy => orthonormal_iff_ite.mp (he y hy), hex, hDe⟩

/-- The bisector identification from the complement of `u` to that of `v`.
The denominator is nonzero near a point where the two unit normals agree. -/
def metricBisectorVector (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  w - (g.inner x w v / (1 + g.inner x u v)) • (u + v)

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem metricBisectorVector_horizontal (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) (hv : g.inner x v v = 1)
    (hd : 1 + g.inner x u v ≠ 0) :
    g.inner x (metricBisectorVector g x u v w) v = 0 := by
  simp only [metricBisectorVector, map_sub, map_smul, map_add,
    sub_apply, smul_apply,
    add_apply, smul_eq_mul]
  rw [hv]
  field_simp
  ring

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem metricBisectorVector_inner (g : SmoothRiemannianMetric I M) (x : M)
    (u v w z : TangentSpace I x)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1)
    (hwu : g.inner x w u = 0) (hzu : g.inner x z u = 0)
    (hd : 1 + g.inner x u v ≠ 0) :
    g.inner x (metricBisectorVector g x u v w) (metricBisectorVector g x u v z) =
      g.inner x w z := by
  have huz := (g.symm x u z).trans hzu
  have hvu := g.symm x v u
  have hvz := g.symm x v z
  simp only [metricBisectorVector, map_sub, map_smul, map_add,
    sub_apply, smul_apply,
    add_apply, smul_eq_mul]
  simp only [hu, hv, hwu, huz, hvu, hvz]
  field_simp
  ring

omit [T2Space M] [FiniteDimensional ℝ E] in
theorem metricBisectorVector_self (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (hw : g.inner x w v = 0) :
    metricBisectorVector g x v v w = w := by
  simp [metricBisectorVector, hw]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Bisector adaptation is smooth wherever its explicit denominator is nonzero. -/
theorem metricBisectorSection_contMDiffAt
    (g : SmoothRiemannianMetric I M)
    (u v e : SmoothTangentField (I := I) (M := M)) (x : M)
    (hd : 1 + g.inner x (u x) (v x) ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, metricBisectorVector g y (u y) (v y) (e y)⟩ :
        Bundle.TotalSpace E (TangentSpace I))) x := by
  have hn :=
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g e v).contMDiffAt (x := x)
  have hd' := (contMDiffAt_const (c := (1 : ℝ))).add
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g u v).contMDiffAt (x := x)
  exact e.contMDiff.contMDiffAt.sub_section
    ((hn.div₀ hd' hd).smul_section (u + v).contMDiff.contMDiffAt)

/-- Adapting a metric-normal section to a varying unit normal gives exactly
its pure-normal first jet. This is an identity of genuine covariant derivatives. -/
theorem metricBisectorSection_covDerivative [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M)
    (u v e : SmoothTangentField (I := I) (M := M)) (x : M)
    (hu : u x = v x) (hv : g.inner x (v x) (v x) = 1)
    (he : g.inner x (e x) (v x) = 0)
    (hDe : metricCov g (fun y => e y) x = 0) (w : TangentSpace I x) :
    metricCov g (fun y => metricBisectorVector g y (u y) (v y) (e y)) x w =
      (-g.inner x (e x) (metricCov g (fun y => v y) x w)) • v x := by
  let n : M → ℝ := fun y => g.inner y (e y) (v y)
  let d : M → ℝ := fun y => 1 + g.inner y (u y) (v y)
  let a : M → ℝ := fun y => -(n y * (d y)⁻¹)
  have hn : ContMDiff I 𝓘(ℝ) ∞ n :=
    DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g e v
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := contMDiff_const.add
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g u v)
  have hdx : d x = 2 := by norm_num [d, hu, hv]
  have hnx : n x = 0 := he
  have ha : MDifferentiableAt I 𝓘(ℝ) a x :=
    ((hn.contMDiffAt.mul (hd.contMDiffAt.inv₀ (by simp [hdx]))).neg).mdifferentiableAt
      (by simp)
  have hax : a x = 0 := by simp [a, hnx]
  have hdn : mvfderiv (I := I) n x w =
      g.inner x (e x) (metricCov g (fun y => v y) x w) := by
    have h := (LeviCivita_isMetricCompatible g).apply
      e.mdifferentiableAt v.mdifferentiableAt w
    change mvfderiv (I := I) n x w =
      g.inner x (metricCov g (fun y => e y) x w) (v x) +
        g.inner x (e x) (metricCov g (fun y => v y) x w) at h
    simpa only [hDe, zero_apply, map_zero, zero_add] using h
  have hda : mvfderiv (I := I) a x w =
      -(g.inner x (e x) (metricCov g (fun y => v y) x w) / 2) := by
    change mvfderiv (I := I) (-(n * fun y => (d y)⁻¹)) x w = _
    rw [mvfderiv_neg, mvfderiv_mul (hn.mdifferentiableAt (by simp))
      ((hd.contMDiffAt.inv₀ (by simp [hdx])).mdifferentiableAt (by simp))]
    simp [hnx, hdx, hdn, div_eq_mul_inv, mul_comm]
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, u y + v y⟩ : Bundle.TotalSpace E (TangentSpace I))) x :=
    (u + v).mdifferentiableAt
  have hterm := (metricCov g).isCovariantDerivativeOnUniv.leibniz hsum ha
  have hadd := (metricCov g).isCovariantDerivativeOnUniv.add
    e.mdifferentiableAt (ha.smul_section hsum)
  have hfun : (fun y => metricBisectorVector g y (u y) (v y) (e y)) =
      (fun y => e y) + a • (fun y => u y + v y) := by
    funext y
    simp [metricBisectorVector, a, n, d, div_eq_mul_inv, sub_eq_add_neg, neg_smul]
    abel
  rw [hfun, hadd, hterm, hDe]
  simp [hax, hda, hu, smul_add]
  module

/-- A prescribed horizontal orthonormal three-frame extends to an actual
horizontal orthonormal frame on a neighborhood, synchronous in every tangent
direction at its center. Unit length of the normal is only needed locally. -/
theorem exists_synchronous_horizontal_frame [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M)
    (v : SmoothTangentField (I := I) (M := M)) (x : M)
    (hv : ∀ᶠ y in nhds x, g.inner y (v y) (v y) = 1)
    (b : Fin 3 → TangentSpace I x)
    (hbv : ∀ i, g.inner x (b i) (v x) = 0)
    (hbb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ Y : Fin 3 → SmoothTangentField (I := I) (M := M),
        (∀ y ∈ U, HorizontalOrthonormalFrameAt g v Y y) ∧
        (∀ i, Y i x = b i) ∧
        ∀ (w : TangentSpace I x) (i : Fin 3),
          metricCov g (fun y => Y i y) x w =
            (-g.inner x (Y i x) (metricCov g (fun y => v y) x w)) • v x := by
  have hvx := hv.self_of_nhds
  let b4 : Fin 4 → TangentSpace I x := Fin.cons (v x) b
  have hb4 (i j : Fin 4) :
      g.inner x (b4 i) (b4 j) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [b4] using hvx
      · have h := (g.symm x (v x) (b j)).trans (hbv j)
        simpa [b4, eq_comm] using h
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa [b4] using hbv i
      · simpa [b4] using hbb i j
  obtain ⟨V, hV, hxV, e, heON, hex, heD⟩ :=
    exists_metric_orthonormal_normal_sections g x b4 hb4
  let d : M → ℝ := fun y => 1 + g.inner y (e 0 y) (v y)
  have hd : ContMDiff I 𝓘(ℝ) ∞ d := contMDiff_const.add
    (DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g (e 0) v)
  have hdx : d x = 2 := by norm_num [d, hex, b4, hvx]
  let W := V ∩ d ⁻¹' ({0}ᶜ)
  have hW : IsOpen W := hV.inter (isOpen_compl_singleton.preimage hd.continuous)
  have hxW : x ∈ W := by simp [W, hxV, hdx]
  let raw : Fin 3 → (y : M) → TangentSpace I y := fun i y =>
    metricBisectorVector g y (e 0 y) (v y) (e i.succ y)
  have hraw (i : Fin 3) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, raw i y⟩ : Bundle.TotalSpace E (TangentSpace I))) W := by
    intro y hy
    exact (metricBisectorSection_contMDiffAt g (e 0) v (e i.succ) y hy.2).contMDiffWithinAt
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_eqOn_nhd
    (ι := Fin 3) (s := raw) (u := W) hraw hW hxW
  have htarget : W ∩ {y | g.inner y (v y) (v y) = 1} ∩
      {y | ∀ i, Y i y = raw i y} ∈ nhds x :=
    Filter.inter_mem (Filter.inter_mem (hW.mem_nhds hxW) hv) hY
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp htarget
  have hYvalue (i : Fin 3) : Y i x = b i := by
    rw [hY.self_of_nhds i]
    change metricBisectorVector g x (e 0 x) (v x) (e i.succ x) = b i
    rw [hex 0, hex i.succ]
    simpa [b4] using metricBisectorVector_self g x (v x) (b i) (hbv i)
  refine ⟨U, hU, hxU, Y, ?_, hYvalue, ?_⟩
  · intro y hy
    have hyT := hUsub hy
    have hyW := hyT.1.1
    have hyv := hyT.1.2
    have heq := hyT.2
    refine ⟨hyv, ?_, ?_⟩
    · intro i
      rw [heq i]
      exact metricBisectorVector_horizontal g y _ _ _ hyv hyW.2
    · intro i j
      rw [heq i, heq j]
      have h0i : g.inner y (e i.succ y) (e 0 y) = 0 := by
        simpa using heON y hyW.1 i.succ 0
      have h0j : g.inner y (e j.succ y) (e 0 y) = 0 := by
        simpa using heON y hyW.1 j.succ 0
      have h00 : g.inner y (e 0 y) (e 0 y) = 1 := by simpa using heON y hyW.1 0 0
      rw [metricBisectorVector_inner g y _ _ _ _ h00 hyv h0i h0j hyW.2]
      simpa using heON y hyW.1 i.succ j.succ
  · intro w i
    have hEq : (fun y => Y i y) =ᶠ[nhds x] raw i := hY.mono fun y hy => hy i
    have hrawSmooth := metricBisectorSection_contMDiffAt g (e 0) v (e i.succ) x
      (by change d x ≠ 0; simp [hdx])
    rw [(metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (Y i).mdifferentiableAt (hrawSmooth.mdifferentiableAt (by simp)) (by simp) hEq]
    have h0 : e 0 x = v x := by simpa [b4] using hex 0
    have hi : g.inner x (e i.succ x) (v x) = 0 := by simpa [hex, b4] using hbv i
    rw [metricBisectorSection_covDerivative g (e 0) v (e i.succ) x h0 hvx hi (heD i.succ) w]
    rw [hYvalue i, hex i.succ]
    rfl

end RicciFlow.VolumeDichotomy
