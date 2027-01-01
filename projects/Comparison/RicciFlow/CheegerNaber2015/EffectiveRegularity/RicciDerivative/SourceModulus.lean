import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Equation
import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.ComponentModulus
import RicciFlow.CheegerNaber2015.EffectiveRegularity.RicciDerivative.Scaling

/-! # Hölder control of the metric forcing under bounded covariant Ricci derivative -/
noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)} {c : ℕ → ℝ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

theorem uniformHolderBound_metricRicciSource (hr : r ≤ 1)
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s))
    {N D : ℝ} (hJ : ∀ s, HasRicciJetBoundOn (g s) (φ s '' U) N D)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (i j : Idx) : UniformHolderBound α (fun s (x : K) => metricRicciSource
      (h s).chart.covariant (h s).chart.principal (h s).chart.parameterConnection
      (h s).chart.raisedRicci i j x) := by
  let Q s := (h s).chart.covariant
  let A s := (h s).chart.principal
  let Γ s := (h s).chart.parameterConnection
  have hR s (z : coordinateBall n r) := (hJ s).ricci (φ s z) ⟨(z : E), z.property, rfl⟩
  have hD s (z : coordinateBall n r) := (hJ s).derivative (φ s z) ⟨(z : E), z.property, rfl⟩
  have hQ := uniformHolderBound_covariant_firstJet hr h hR hα ha hK hKU
  have hA := uniformHolderBound_principal h ha.le hK.isBounded hKU
  have hΓ := uniformHolderBound_connection hr h hR hα ha hK hKU
  have hDQ (i j a : Idx) : UniformHolderBound α (fun s (x : K) => partialDeriv a (Q s i j) x) :=
    (hQ i j).2.clm (ContinuousLinearMap.apply ℝ ℝ (modelBasis n a))
  have hDA (i j a : Idx) : UniformHolderBound α (fun s (x : K) => partialDeriv a (A s i j) x) := by
    have hId s (x : K) := (h s).chart.partial_principal (hKU x.property) a i j
    have hpoly := (uniformHolderBound_const (-1 : ℝ)).mul
      (uniformHolderBound_sum fun l => uniformHolderBound_sum fun b =>
        ((hA i l).mul (hDQ l b a)).mul (hA b j))
    simp only [neg_one_mul] at hpoly
    change UniformHolderBound α (fun s (x : K) => partialDeriv a ((h s).chart.principal i j) x)
    simp_rw [fun s (x : K) => hId s x]
    exact hpoly
  have hRic (a b : Idx) : UniformHolderBound α (fun s (x : K) => (h s).chart.raisedRicci a b x) :=
    uniformHolderBound_sum fun l => uniformHolderBound_sum fun k =>
      ((hA a l).mul (hA b k)).mul
        (uniformHolderBound_ricciComponent h hR hD ha.le hK.isBounded hKU ![l, k])
  have hG (i a b : Idx) : UniformHolderBound α (fun s (x : K) =>
      parameterGradientPair (A s) (Q s i a) (A s a b) x) :=
    uniformHolderBound_sum fun l => uniformHolderBound_sum fun k =>
      ((hA l k).mul (hDQ i a l)).mul (hDA a b k)
  have hH (i j : Idx) : UniformHolderBound α (fun s (x : K) =>
      inverseHessianPairing (A s) (Γ s) i j x) :=
    uniformHolderBound_sum fun a => uniformHolderBound_sum fun b =>
      uniformHolderBound_sum fun l => uniformHolderBound_sum fun k =>
        (((hA a l).mul (hA b k)).mul (hΓ a b i)).mul (hΓ l k j)
  have h₂ : UniformHolderBound α (fun (_ : ℕ) (_ : K) => (2 : ℝ)) := uniformHolderBound_const 2
  have hsum := uniformHolderBound_sum fun b => (uniformHolderBound_sum fun a =>
    (((hQ i a).1.mul ((h₂.mul (hH a b)).add (h₂.mul (hRic a b)))).add
      (h₂.mul (hG i a b)))).mul (hQ b j).1
  simpa only [metricRicciSource, Q, A, Γ, neg_one_mul] using
    (uniformHolderBound_const (-1 : ℝ)).mul hsum

end DifferentialGeometry.HarmonicRadius
