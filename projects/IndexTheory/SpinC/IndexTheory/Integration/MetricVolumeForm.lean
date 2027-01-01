import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Tensor.RSTensor.Defs
import DifferentialGeometry.Tensor.Alternating.Orientation
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Canonical smooth metric volume form

The fiber form is `Orientation.volumeForm` for the metric's actual inner
product. Smoothness follows from the signed square root of the Gram determinant
in each tangent chart; the orientation sign is locally constant. The public
construction accepts the degree certified by `ManifoldOrientation`.

The smooth bundle construction assumes a nontrivial model space, covering the
three- and four-dimensional consumers. The fiber construction and its
normalization also apply in dimension zero.
-/

open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace IndexTheory

attribute [local instance] Classical.propDecidable


attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem volumeForm_apply_basis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} [Fact (finrank ℝ V = n)]
    (hn : 0 < n) (o : Orientation ℝ V (Fin n)) (b : Basis (Fin n) ℝ V) :
    o.volumeForm b =
      (if b.orientation = o then 1 else -1) * Real.sqrt (Matrix.gram ℝ b).det := by
  classical
  let c := o.finOrthonormalBasis hn (Fact.out : finrank ℝ V = n)
  have hc : c.toBasis.orientation = o := o.finOrthonormalBasis_orientation hn Fact.out
  have hd : (Matrix.gram ℝ b).det = (c.toBasis.det b) ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul c b, Matrix.det_mul, Matrix.det_conjTranspose]
    simp only [star_trivial, sq]
    rfl
  rw [o.volumeForm_robust c hc, hd, Real.sqrt_sq_eq_abs]
  have hne : c.toBasis.det b ≠ 0 := (c.toBasis.isUnit_det b).ne_zero
  have hpos : 0 < c.toBasis.det b ↔ b.orientation = o := by
    rw [← c.toBasis.orientation_eq_iff_det_pos b, hc]
    exact eq_comm
  split_ifs with h
  · rw [one_mul, abs_of_pos (hpos.mpr h)]
  · have hneg : c.toBasis.det b < 0 := lt_of_le_of_ne (le_of_not_gt (mt hpos.mp h)) hne
    rw [neg_one_mul, abs_of_neg hneg, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private def metricVolumeFormAtFinrank (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) (x : M) :
    TangentSpace I x [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  exact {
    toAlternatingMap := (o.orientation x).volumeForm
    cont := DifferentialGeometry.ContinuousAlternatingMap.continuous_topForm rfl _ }

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricVolumeFormAt_apply_orthonormalBasisFinrank
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.toBasis.orientation = o.orientation x → metricVolumeFormAtFinrank g o x b = 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  intro b hb
  change (o.orientation x).volumeForm b = 1
  rw [(o.orientation x).volumeForm_robust b hb]
  exact b.toBasis.det_self

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricVolumeFormAt_oppositeFinrank
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) (x : M) :
    metricVolumeFormAtFinrank g o.opposite x = -metricVolumeFormAtFinrank g o x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  apply ContinuousAlternatingMap.ext
  intro v
  change (-o.orientation x).volumeForm v = -((o.orientation x).volumeForm v)
  rw [Orientation.volumeForm_neg_orientation]
  rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private def modelTopForm : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ where
  toAlternatingMap := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).det
  cont := DifferentialGeometry.ContinuousAlternatingMap.continuous_topForm rfl _

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricVolumeFormAt_in_chartFinrank [Nontrivial E]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E))
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    (metricVolumeFormAtFinrank g o x).compContinuousLinearMap
        ((trivializationAt E (TangentSpace I) p).symmL ℝ x) =
      ((if (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).orientation =
            o.inChart p x hx then (1 : ℝ) else -1) *
          DifferentialGeometry.Integral.Measure.chartDensity g p x) • modelTopForm := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  let b₀ := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  let b := DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) p hx
  let t := (trivializationAt E (TangentSpace I) p).continuousLinearEquivAt ℝ x hx
  have hmap : Orientation.map (Fin (finrank ℝ E)) t.toLinearEquiv b.orientation =
      b₀.orientation := by
    rw [← b.orientation_map]
    congr 1
    apply Basis.eq_of_apply_eq
    intro i
    exact t.apply_symm_apply (b₀ i)
  have horient : b.orientation = o.orientation x ↔ b₀.orientation = o.inChart p x hx := by
    rw [← hmap]
    change b.orientation = o.orientation x ↔
      Orientation.map (Fin (finrank ℝ E)) t.toLinearEquiv b.orientation =
        Orientation.map (Fin (finrank ℝ E)) t.toLinearEquiv (o.orientation x)
    exact (Orientation.map (Fin (finrank ℝ E)) t.toLinearEquiv).injective.eq_iff.symm
  have hgram : Matrix.gram ℝ b =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g p x := by
    ext i j
    rw [Matrix.gram_apply,
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    change g.inner x (b i) (b j) = _
    rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply,
      DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply]
  let L := (metricVolumeFormAtFinrank g o x).compContinuousLinearMap
    ((trivializationAt E (TangentSpace I) p).symmL ℝ x)
  have hvalue : L b₀ =
      (if b₀.orientation = o.inChart p x hx then (1 : ℝ) else -1) *
        DifferentialGeometry.Integral.Measure.chartDensity g p x := by
    change metricVolumeFormAtFinrank g o x (fun i =>
      (trivializationAt E (TangentSpace I) p).symmL ℝ x (b₀ i)) = _
    have hv : (fun i => (trivializationAt E (TangentSpace I) p).symmL ℝ x (b₀ i)) = b := by
      funext i
      exact (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) p hx i).symm
    rw [hv]
    change (o.orientation x).volumeForm b = _
    rw [volumeForm_apply_basis (Module.finrank_pos (R := ℝ) (M := E)), hgram]
    simp only [horient, DifferentialGeometry.Integral.Measure.chartDensity]
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change L.toAlternatingMap = _
  rw [L.toAlternatingMap.eq_smul_basis_det b₀]
  change L b₀ • b₀.det = _
  rw [hvalue]
  rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricVolumeFormAt_contMDiffFinrank [Nontrivial E]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ) x
        (metricVolumeFormAtFinrank g o x)) := by
  classical
  intro x
  let t := trivializationAt E (TangentSpace I) x
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let A := trivializationAt (E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (finrank ℝ E)) E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ)) x
  have hxA : x ∈ A.baseSet := by
    change x ∈ t.baseSet ∩ univ
    exact ⟨hx, mem_univ x⟩
  apply (A.contMDiffAt_section_iff hxA).mpr
  obtain ⟨U, hU, hxU, hUt, ho⟩ := o.locally_constant x x hx
  let c : ℝ := if (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).orientation =
      o.inChart x x hx then 1 else -1
  have hd : ContMDiffAt I 𝓘(ℝ) ∞
      (DifferentialGeometry.Integral.Measure.chartDensity g x) x :=
    (DifferentialGeometry.Integral.Measure.chartDensity_contMDiffOn g x).contMDiffAt
      (t.open_baseSet.mem_nhds hx)
  have hs : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ) ∞
      (fun y => (c * DifferentialGeometry.Integral.Measure.chartDensity g x y) •
        (modelTopForm : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ)) x :=
    (contMDiffAt_const.mul hd).smul contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hxU] with y hy
  change (trivializationAt (E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (finrank ℝ E)) E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ)) x ⟨y, metricVolumeFormAtFinrank g o y⟩).2 = _
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply,
    metricVolumeFormAt_in_chartFinrank g o x y (hUt hy)]
  have horient : o.inChart x y (hUt hy) = o.inChart x x hx := ho y hy
  rw [horient]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private def metricVolumeFormFinrank [Nontrivial E]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) :
    DifferentialGeometry.DifferentialForm I M (finrank ℝ E) :=
  ⟨metricVolumeFormAtFinrank g o, metricVolumeFormAt_contMDiffFinrank g o⟩

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem metricVolumeForm_apply_orthonormalBasisFinrank [Nontrivial E]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (finrank ℝ E)) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
      b.toBasis.orientation = o.orientation x → metricVolumeFormFinrank g o x b = 1 :=
  metricVolumeFormAt_apply_orthonormalBasisFinrank g o x

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The metric top form determined by the given orientation. The degree is read
from the orientation's dimension certificate, so no definitional dimension
identification is required by consumers. -/
def metricVolumeFormAt {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ := by
  have hn := o.dimension_eq
  subst n
  exact metricVolumeFormAtFinrank g o x

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical smooth volume form of an oriented Riemannian manifold. -/
def metricVolumeForm [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) :
    DifferentialGeometry.DifferentialForm I M n := by
  have hn := o.dimension_eq
  subst n
  exact metricVolumeFormFinrank g o

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricVolumeForm_apply [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    metricVolumeForm g o x = metricVolumeFormAt g o x := by
  have hn := o.dimension_eq
  subst n
  rfl

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricVolumeFormAt_apply_orthonormalBasis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x),
      b.toBasis.orientation = o.orientation x → metricVolumeFormAt g o x b = 1 := by
  have hn := o.dimension_eq
  subst n
  exact metricVolumeFormAt_apply_orthonormalBasisFinrank g o x

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricVolumeForm_apply_orthonormalBasis [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∀ b : OrthonormalBasis (Fin n) ℝ (TangentSpace I x),
      b.toBasis.orientation = o.orientation x → metricVolumeForm g o x b = 1 := by
  have hn := o.dimension_eq
  subst n
  exact metricVolumeForm_apply_orthonormalBasisFinrank g o x

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
theorem metricVolumeFormAt_opposite {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) :
    metricVolumeFormAt g o.opposite x = -metricVolumeFormAt g o x := by
  have hn := o.dimension_eq
  subst n
  exact metricVolumeFormAt_oppositeFinrank g o x

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every oriented positive-dimensional tangent space has a positively oriented
basis orthonormal for the specified metric. -/
theorem exists_pos_metricOrthonormalBasis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) (hn : 0 < n) :
    ∃ b : Basis (Fin n) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
      b.orientation = o.orientation x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hdim : finrank ℝ (TangentSpace I x) = n := o.dimension_eq
  let b := (o.orientation x).finOrthonormalBasis hn hdim
  refine ⟨b.toBasis, ?_, (o.orientation x).finOrthonormalBasis_orientation hn hdim⟩
  intro i j
  change inner ℝ (b i) (b j) = _
  exact b.inner_eq_ite i j

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Metric-explicit normalization, avoiding any inner-product instance at the
consumer's call site. -/
theorem metricVolumeFormAt_apply_basis {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    metricVolumeFormAt g o x b = 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have horth : Orthonormal ℝ b := orthonormal_iff_ite.mpr hON
  have h := metricVolumeFormAt_apply_orthonormalBasis g o x (b.toOrthonormalBasis horth)
    (by simpa only [Basis.toBasis_toOrthonormalBasis] using hpos)
  simpa only [Basis.coe_toOrthonormalBasis] using h

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- Evaluation in any basis is its orientation sign times the square root of
the determinant of the metric Gram matrix. -/
theorem metricVolumeFormAt_apply_basis_eq_signed_sqrt_det [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M)
    (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    metricVolumeFormAt g o x b =
      (if b.orientation = o.orientation x then (1 : ℝ) else -1) *
        Real.sqrt (Matrix.of (fun i j => g.inner x (b i) (b j))).det := by
  have hn := o.dimension_eq
  subst n
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  change (o.orientation x).volumeForm b = _
  rw [volumeForm_apply_basis (Module.finrank_pos (R := ℝ) (M := E))]
  rfl

end IndexTheory
