import DifferentialGeometry.Geometry.Submanifold.Gauss
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauss and Codazzi

Ziyang Qin's DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342,
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
Use the standard order ⟨R(X,Y)Z,W⟩. The scalar form b has sign B = -b N.
For Codazzi work in parameters, with dN = dP ∘ L locally.
-/

noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace GaussCodazzi

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Curvature

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric I M} {f : M → V} {p : M}

theorem ambient_zero (q : V) (x y z w : TangentSpace 𝓘(ℝ, V) q) :
    metricRm04StandardAt euclideanMetric q x y z w = 0 := by
  unfold metricRm04StandardAt tensor04StandardAt
  rw [euclideanMetric_metricRm04At_eq_zero]
  rfl

variable (h : IsRiemannianIsometricImmersion g euclideanMetric f)

include h in
theorem gauss (x y z w : TangentSpace I p) :
    metricRm04StandardAt g p x y z w =
      @inner ℝ V _ (secondFundamentalFormAmbientAt g euclideanMetric f p x w)
        (secondFundamentalFormAmbientAt g euclideanMetric f p y z) -
      @inner ℝ V _ (secondFundamentalFormAmbientAt g euclideanMetric f p x z)
        (secondFundamentalFormAmbientAt g euclideanMetric f p y w) := by
  rw [gauss_equation_of_inner_map h.contMDiff h.inner_map,
    ambient_zero, zero_add]
  rfl

include h in
theorem plane (x y : TangentSpace I p) (hx : g.inner p x x = 1)
    (hy : g.inner p y y = 1) (hxy : g.inner p x y = 0) :
    sectionalCurvature g p x y =
      @inner ℝ V _ (secondFundamentalFormAmbientAt g euclideanMetric f p x x)
        (secondFundamentalFormAmbientAt g euclideanMetric f p y y) -
      (@Norm.norm V _ (secondFundamentalFormAmbientAt g euclideanMetric f p x y)) ^ 2 := by
  have e := secondFundamentalFormAmbientAt_symmetric g euclideanMetric
    (h.contMDiff.contMDiffAt.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)) y x
  rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g p x y hx hy hxy,
    gauss h, e]
  let b : V := secondFundamentalFormAmbientAt g euclideanMetric f p x y
  let a : V := secondFundamentalFormAmbientAt g euclideanMetric f p x x
  let d : V := secondFundamentalFormAmbientAt g euclideanMetric f p y y
  exact congrArg (fun t : ℝ => ⟪a, d⟫ - t) (real_inner_self_eq_norm_sq b)

omit [FiniteDimensional ℝ V] in
theorem normal_pair (n : V) (hn : ⟪n, n⟫ = 1) (s t : ℝ) :
    ⟪(-s) • n, (-t) • n⟫ = s * t := by
  rw [real_inner_smul_left, real_inner_smul_right, hn]
  ring

variable {n : V} (hn : ⟪n, n⟫ = 1)
    {b : TangentSpace I p → TangentSpace I p → ℝ}
    (hb : ∀ x y, (secondFundamentalFormAmbientAt g euclideanMetric f p x y : V) = (-b x y) • n)

include h hn hb

theorem scalar_gauss (x y z w : TangentSpace I p) :
    metricRm04StandardAt g p x y z w = b x w * b y z - b x z * b y w := by
  rw [gauss h, hb, hb, hb, hb, normal_pair _ hn, normal_pair _ hn]

theorem ratio (x y : TangentSpace I p) :
    sectionalCurvature g p x y =
      (b x x * b y y - b x y * b y x) / (g.inner p x x * g.inner p y y - (g.inner p x y)^2) := by
  rw [sectionalCurvature_eq_metricRm04StandardAt_div, scalar_gauss h hn hb]

theorem determinant (x y : TangentSpace I p) (hx : g.inner p x x = 1)
    (hy : g.inner p y y = 1) (hxy : g.inner p x y = 0) :
    sectionalCurvature g p x y = b x x * b y y - b x y * b y x := by
  rw [ratio h hn hb, hx, hy, hxy]
  ring

theorem principal (x y : TangentSpace I p) (hx : g.inner p x x = 1)
    (hy : g.inner p y y = 1) (hxy : g.inner p x y = 0) (hd : b x y = 0) :
    sectionalCurvature g p x y = b x x * b y y := by
  rw [determinant h hn hb x y hx hy hxy, hd, zero_mul, sub_zero]

theorem umbilic (x y : TangentSpace I p) (hi : LinearIndependent ℝ ![x,y])
    (k : ℝ) (hk : ∀ u v, b u v = k * g.inner p u v) :
    sectionalCurvature g p x y = k ^ 2 := by
  have hpos := sectionalCurvatureDenominator_pos_of_linearIndependent g p x y hi
  rw [sectionalCurvatureDenominator_def] at hpos
  rw [ratio h hn hb, hk, hk, hk, hk, g.symm p y x, div_eq_iff hpos.ne']
  ring

theorem intrinsic {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {j : M → W}
    (hj : IsRiemannianIsometricImmersion g euclideanMetric j)
    {n' : W} (hn' : ⟪n', n'⟫ = 1)
    {b' : TangentSpace I p → TangentSpace I p → ℝ}
    (hb' : ∀ x y, (secondFundamentalFormAmbientAt g euclideanMetric j p x y : W) = (-b' x y) • n')
    (x y : TangentSpace I p) :
    b x x * b y y - b x y * b y x = b' x x * b' y y - b' x y * b' y x :=
  (scalar_gauss h hn hb x y y x).symm.trans (scalar_gauss hj hn' hb' x y y x)

end Curvature

section Parameters

variable {P N : E → V} {L : E → E →L[ℝ] E} {p : E}

theorem differentiate_normal (hP : ContDiffAt ℝ 2 P p) (hL : DifferentiableAt ℝ L p)
    (h : ∀ᶠ q in 𝓝 p, ∀ y, fderiv ℝ N q y = fderiv ℝ P q (L q y)) (x y : E) :
    fderiv ℝ (fun q => fderiv ℝ N q y) p x =
      fderiv ℝ P p (fderiv ℝ L p x y) + fderiv ℝ (fderiv ℝ P) p x (L p y) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ P) p := hP.fderiv_right (by norm_num)
  have h2 := hL.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) y p)
  have h3 := (h1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply h2
  have e : (fun q => fderiv ℝ N q y) =ᶠ[𝓝 p] fun q => fderiv ℝ P q (L q y) :=
    h.mono fun _ hq => hq y
  rw [(h3.congr_of_eventuallyEq e).fderiv]
  simp

theorem directional (hN : ContDiffAt ℝ 2 N p) (x y : E) :
    fderiv ℝ (fun q => fderiv ℝ N q y) p x = fderiv ℝ (fderiv ℝ N) p x y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ N) p := hN.fderiv_right (by norm_num)
  rw [((h1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) y p)).fderiv]
  simp

/-- Christoffel bilinear map obtained by taking the tangential part in parameters. -/
def gamma (P : E → V) (p : E) (π : V →ₗ[ℝ] E) (x y : E) : E :=
  π (fderiv ℝ (fderiv ℝ P) p x y)

/-- Covariant derivative of the operator with the parameter connection. -/
def change (P : E → V) (L : E → E →L[ℝ] E) (p : E) (π : V →ₗ[ℝ] E) (x y : E) : E :=
  fderiv ℝ L p x y + gamma P p π x (L p y) - L p (gamma P p π x y)

theorem projected (hP : ContDiffAt ℝ 2 P p) (hN : ContDiffAt ℝ 2 N p)
    (hL : DifferentiableAt ℝ L p)
    (h : ∀ᶠ q in 𝓝 p, ∀ y, fderiv ℝ N q y = fderiv ℝ P q (L q y))
    (π : V →ₗ[ℝ] E) (hπ : ∀ u, π (fderiv ℝ P p u) = u) (x y : E) :
    change P L p π x y =
      π (fderiv ℝ (fderiv ℝ N) p x y) - L p (gamma P p π x y) := by
  unfold change
  rw [← directional hN, differentiate_normal hP hL h, map_add, hπ]
  rfl

theorem codazzi (hP : ContDiffAt ℝ 2 P p) (hN : ContDiffAt ℝ 2 N p)
    (hL : DifferentiableAt ℝ L p)
    (h : ∀ᶠ q in 𝓝 p, ∀ y, fderiv ℝ N q y = fderiv ℝ P q (L q y))
    (π : V →ₗ[ℝ] E) (hπ : ∀ u, π (fderiv ℝ P p u) = u) (x y : E) :
    change P L p π x y = change P L p π y x := by
  rw [projected hP hN hL h π hπ, projected hP hN hL h π hπ]
  unfold gamma
  rw [hN.isSymmSndFDerivAt (by simp) x y, hP.isSymmSndFDerivAt (by simp) x y]

end Parameters

end GaussCodazzi
