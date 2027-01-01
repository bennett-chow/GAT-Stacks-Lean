/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionStatement
import RicciFlow.Geometry.Operator.Hessian.MetricVariation
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutator
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionIdentityAlgebra
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.Expansion
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Intrinsic

/-!
# The evolution identity of `|∇²u|²` under Ricci flow

Along a Ricci flow, for a solution `u` of the heat equation,
`∂_t |∇²u|² = Δ |∇²u|² - 2 |∇³u|² + 4 Σ R_{kijl} u_{kl} u_{ij}`.

* `hessianEvolutionIdentityOn_of_children`: the identity from the first variation of the Hessian
  (`HessianMetricVariationStatement`) and the commutator `Δ∇²f - ∇²Δf`
  (`HessianLaplacianCommutatorStatement`).
* `hessianEvolutionIdentity_of_commutator`: `HessianEvolutionIdentityStatement`, given the
  commutator statement; the metric-variation child is proved (`hessianMetricVariation`).
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.HeatGradient RicciFlow.Geometry.HessianEvolution
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

universe u uE

/-- The evolution identity of `|∇²u|²` on `M`, from the two tensor-calculus children. -/
theorem hessianEvolutionIdentityOn_of_children
    (h1 : HessianMetricVariationStatement.{u, uE})
    (h2 : HessianLaplacianCommutatorStatement.{u, uE})
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] :
    HessianEvolutionIdentityOn 𝓘(ℝ, E) M := by
  intro D S hS Du u hu t htD htu x
  classical
  set g := S.base.metric t with hg
  have hut : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u t) := hu.sliceSmooth t (Du.regular_subset htu)
  set b := Classical.choose (exists_orthonormal_basis g x) with hb
  have horth : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 :=
    Classical.choose_spec (exists_orthonormal_basis g x)
  set Lu : M → ℝ := laplacian (metricCov g) g (u t) with hLu_def
  have hLu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ Lu := contMDiff_laplacian_leviCivita g hut
  set tR : D.RegularTime := ⟨t, htD⟩
  have hmetric : ∀ y v w, HasDerivAt (fun s => (S.base.metric s).inner y v w)
      (((-2 : ℝ) • S.ricci t) y (vec2 v w)) t := by
    intro y v w
    simpa [ContMDiffSection.coe_smul, Tensor0SSpace.smul_apply,
      SolutionOn.ricci, SolutionOn.ricciAt] using metricDerivAt S hS tR y v w
  have hsmooth : ∀ (Y Z : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E))) (y : M),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (S.base.metric p.1).inner p.2 (Y p.2) (Z p.2)) (t, y) := by
    intro Y Z y
    simpa using (hS.smoothMetric.pairSmoothAt (x := y)
      (D.regular_isOpen.mem_nhds htD) ![Y, Z]).of_le
        (show (2 : WithTop ℕ∞) ≤ ∞ from by
          change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr le_top)
  have hutime : ∀ y, HasDerivAt (fun s => u s y) (Lu y) t := by
    intro y
    have h := hu.equation t htu y
    simp only [zero_mul, add_zero] at h
    exact h
  set Hdot : Tensor0SSpace 2 𝓘(ℝ, E) x := hessTensorAt g Lu x -
      bilinearCovectorComp (leviCivitaVariation S.base.metric t x)
        (differential1FormFun (I := 𝓘(ℝ, E)) (u t) x) with hHdot
  have hH : ∀ V : Fin 2 → TangentSpace 𝓘(ℝ, E) x,
      HasDerivAt (fun s => hessTensorAt (S.base.metric s) (u s) x V) (Hdot V) t :=
    fun V => h1 E M S.base.metric ((-2 : ℝ) • S.ricci t) t hmetric hsmooth Du.regular
      Du.regular_isOpen htu u Lu hu.jointSmooth hLu hutime x V
  have hgx : ∀ X Y : TangentSpace 𝓘(ℝ, E) x,
      HasDerivAt (fun r => (S.base.metric r).inner x X Y)
        ((-2 : ℝ) * S.ricciAt t x (fun a : Fin 2 => if a = 0 then X else Y)) t :=
    fun X Y => metricDerivAt S hS tR x X Y
  have hinner := hasDerivAt_inner0S_of_metric_variation_in_basis (s := 2) S.base.metric
    (S.ricciAt t x) (fun r => hessTensorAt (S.base.metric r) (u r) x)
    (fun r => hessTensorAt (S.base.metric r) (u r) x) Hdot Hdot b hgx hH hH
  set Hs := hessianSec (metricCov g) (metricCov_smooth g) (u t) hut with hHs
  have hHsx : Hs x = hessTensorAt g (u t) x := hessianSec_eq_hessTensorAt g hut x
  have hA : TotalNabla0SRealizes 2 ((flowG S).connection t) Hs (covStep g 2 Hs) := by
    intro X y slots
    rw [covStep_apply]
    exact totalNabla0SFun_apply_section 2 (metricCov g) X Hs y slots
  have h2A : TotalNabla0SRealizes 3 ((flowG S).connection t) (covStep g 2 Hs)
      (covStep g 3 (covStep g 2 Hs)) := by
    intro X y slots
    rw [covStep_apply]
    exact totalNabla0SFun_apply_section 3 (metricCov g) X (covStep g 2 Hs) y slots
  have hlap := laplacianAt_inner0S_eq_orthonormal (G := flowG S) (t := t) (x := x)
    Hs (covStep g 2 Hs) (covStep g 3 (covStep g 2 Hs)) Hs (covStep g 2 Hs)
    (covStep g 3 (covStep g 2 Hs)) hA h2A hA h2A (metricCov_smooth g) b horth
  have hlapfun : (fun y => inner0S ((flowG S).metric t) y 2 (Hs y) (Hs y)) =
      hessNormSq g (u t) := by
    funext y
    rw [hessNormSq_eq g hut y]
    rfl
  rw [hlapfun] at hlap
  have hinv : MetricInverseInBasis g x b (identityInvMetric (Idx := Fin _)) :=
    metricInverseInBasis_identity_of_orthonormal g b horth
  have h3 : hess3NormSq g (u t) x = ∑ e, normSq0S g x 2
      (tensor0SCurry 2 x (covStep g 2 Hs x) (b e)) := by
    rw [hess3NormSq_eq g hut x, normSq0S_curry_sum g x 2 b hinv]
  have hbinv : basisInvMetric g x b = identityInvMetric := by
    funext i j
    have h := (basisInvMetric_isInverse g x b i j).1
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    rw [h]
    simp [identityInvMetric, diagonalInvMetric]
  have hvec2 : ∀ i j : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
      (fun p : Fin 2 => b (![i, j] p)) = vec2 (b i) (b j) := by
    intro i j
    funext p
    fin_cases p <;> rfl
  have hinner2 : ∀ A B : Tensor0SSpace 2 𝓘(ℝ, E) x, inner0S g x 2 A B =
      ∑ i, ∑ j, A (vec2 (b i) (b j)) * B (vec2 (b i) (b j)) := by
    intro A B
    rw [inner0S_orthoBasis_eq_compContract g b horth A B, sum_fin_two_fun]
    simp only [tensor0SComponent, hvec2]
  have hsymm : ∀ a c, hessTensorAt g (u t) x (vec2 (b a) (b c)) =
      hessTensorAt g (u t) x (vec2 (b c) (b a)) := by
    intro a c
    rw [hessTensorAt_apply, hessTensorAt_apply]
    exact hessFun_symm_of_boundaryless g hut x _ _
  have hP : hessRmPairing g (u t) x = ∑ k, ∑ i, ∑ j, ∑ l,
      curvCovDeriv g 0 x (vec4 (b k) (b i) (b j) (b l)) *
        (hessTensorAt g (u t) x (vec2 (b k) (b l)) *
          hessTensorAt g (u t) x (vec2 (b i) (b j))) := by
    simp only [hessRmPairing, hut, dite_true]
    rw [← hb, sum_fin_four_fun]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hessianSec_eq_hessTensorAt g hut x]
    have h4 : (fun p : Fin 4 => b (![k, i, j, l] p)) = vec4 (b k) (b i) (b j) (b l) := by
      funext p
      fin_cases p <;> rfl
    have h2a : (fun q : Fin 2 => b (![![k, i, j, l] 0, ![k, i, j, l] 3] q)) =
        vec2 (b k) (b l) := by
      funext q
      fin_cases q <;> rfl
    have h2b : (fun q : Fin 2 => b (![![k, i, j, l] 1, ![k, i, j, l] 2] q)) =
        vec2 (b i) (b j) := by
      funext q
      fin_cases q <;> rfl
    rw [h4, h2a, h2b]
  have hrepr : ∀ (Z : TangentSpace 𝓘(ℝ, E) x) l, b.repr Z l = g.inner x Z (b l) := by
    intro Z l
    rw [basis_repr_eq_sum_inv_inner g x b identityInvMetric hinv Z l, Finset.sum_eq_single l]
    · simp [identityInvMetric, diagonalInvMetric]
    · intro m _ hm
      simp [identityInvMetric, diagonalInvMetric, Ne.symm hm]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hbil : ∀ i j, bilinearCovectorComp (leviCivitaVariation S.base.metric t x)
      (differential1FormFun (I := 𝓘(ℝ, E)) (u t) x) (vec2 (b i) (b j)) =
      ∑ l, (-(totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b i) (vec2 (b j) (b l)))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b j) (vec2 (b i) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b l) (vec2 (b i) (b j)))) *
        mvfderiv (I := 𝓘(ℝ, E)) (u t) x (b l) := by
    intro i j
    have happ : bilinearCovectorComp (leviCivitaVariation S.base.metric t x)
        (differential1FormFun (I := 𝓘(ℝ, E)) (u t) x) (vec2 (b i) (b j)) =
        differential1FormFun (I := 𝓘(ℝ, E)) (u t) x
          (fun _ : Fin 1 => leviCivitaVariation S.base.metric t x (b j) (b i)) :=
      bilinearCovectorComp_apply (leviCivitaVariation S.base.metric t x)
        (differential1FormFun (I := 𝓘(ℝ, E)) (u t) x) (vec2 (b i) (b j))
    rw [happ, differential1FormFun_apply_eq_mvfderiv]
    conv_lhs => rw [← b.sum_repr (leviCivitaVariation S.base.metric t x (b j) (b i))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, hrepr]
    have hLV := leviCivita_variation_pair_eq_neg_ricci_cov_deriv S hS tR x (b i) (b j) (b l)
    have hLV' : g.inner x (leviCivitaVariation S.base.metric t x (b j) (b i)) (b l) =
        -totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b i) (vec2 (b j) (b l))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b j) (vec2 (b i) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b l) (vec2 (b i) (b j))) := hLV
    rw [hLV']
  have hRic : ∀ i j, metricRicci g x (vec2 (b i) (b j)) = S.ricciAt t x (vec2 (b i) (b j)) := by
    intro i j
    rw [metricRicci_apply]
    rfl
  have hD : ∀ i j, Hdot (vec2 (b i) (b j)) -
      metricTrace0S2TensorInBasis b identityInvMetric (covStep g 3 (covStep g 2 Hs) x)
        (vec2 (b i) (b j)) =
      2 * ∑ k, ∑ l, curvCovDeriv g 0 x (vec4 (b k) (b i) (b j) (b l)) *
          hessTensorAt g (u t) x (vec2 (b k) (b l)) -
        ∑ l, (S.ricciAt t x (vec2 (b i) (b l)) * hessTensorAt g (u t) x (vec2 (b j) (b l)) +
          S.ricciAt t x (vec2 (b j) (b l)) * hessTensorAt g (u t) x (vec2 (b i) (b l))) := by
    intro i j
    have hc := h2 E M g (u t) hut x _ b horth i j
    rw [← hHs, ← hLu_def, hHsx] at hc
    simp only [hRic] at hc
    rw [hc, hHdot, sub_apply, hbil i j]
    have hneg : ∀ l, (-(totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b i) (vec2 (b j) (b l)))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b j) (vec2 (b i) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b l) (vec2 (b i) (b j)))) * mvfderiv (I := 𝓘(ℝ, E)) (u t) x (b l) =
        -((totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b i) (vec2 (b j) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b j) (vec2 (b i) (b l))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b l) (vec2 (b i) (b j)))) * mvfderiv (I := 𝓘(ℝ, E)) (u t) x (b l)) :=
      fun l => by ring
    rw [Finset.sum_congr rfl fun l _ => hneg l, Finset.sum_neg_distrib]
    ring
  have hQ : ∀ i a, (S.ricciAt t x fun q : Fin 2 => if q = 0 then b i else b a) =
      S.ricciAt t x (vec2 (b i) (b a)) := fun _ _ => rfl
  have halg := hessEvolution_index_algebra
    (fun i j => hessTensorAt g (u t) x (vec2 (b i) (b j)))
    (fun i j => S.ricciAt t x (vec2 (b i) (b j)))
    (fun i j => Hdot (vec2 (b i) (b j)))
    (fun i j => metricTrace0S2TensorInBasis b identityInvMetric (covStep g 3 (covStep g 2 Hs) x)
        (vec2 (b i) (b j)))
    (fun k i j l => curvCovDeriv g 0 x (vec4 (b k) (b i) (b j) (b l))) hsymm hD
  have hcomm : ∑ i, ∑ j, hessTensorAt g (u t) x (vec2 (b i) (b j)) *
        metricTrace0S2TensorInBasis b identityInvMetric (covStep g 3 (covStep g 2 Hs) x)
          (vec2 (b i) (b j)) =
      ∑ i, ∑ j, metricTrace0S2TensorInBasis b identityInvMetric (covStep g 3 (covStep g 2 Hs) x)
          (vec2 (b i) (b j)) * hessTensorAt g (u t) x (vec2 (b i) (b j)) := by
    simp_rw [mul_comm (hessTensorAt g (u t) x _)]
  refine (hinner.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Du.regular_mem_nhds htu] with r hr
    rw [hessNormSq_eq _ (hu.sliceSmooth r hr), hessianSec_eq_hessTensorAt _ (hu.sliceSmooth r hr)]
    rfl
  have hlap' : laplacianAt (flowG S) t (hessNormSq g (u t)) x =
      inner0S g x 2 (metricTrace0S2TensorInBasis b identityInvMetric
          (covStep g 3 (covStep g 2 Hs) x)) (Hs x) +
        2 * ∑ e, inner0S g x 2 (tensor0SCurry 2 x (covStep g 2 Hs x) (b e))
          (tensor0SCurry 2 x (covStep g 2 Hs x) (b e)) +
        inner0S g x 2 (Hs x) (metricTrace0S2TensorInBasis b identityInvMetric
          (covStep g 3 (covStep g 2 Hs) x)) := hlap
  rw [← hg]
  rw [hlap', h3, hbinv, metricVariationContract_two_identity, hP, hHsx, hinner2 Hdot,
    hinner2 (hessTensorAt g (u t) x) Hdot, hinner2 _ (hessTensorAt g (u t) x),
    hinner2 (hessTensorAt g (u t) x) (metricTrace0S2TensorInBasis b identityInvMetric
          (covStep g 3 (covStep g 2 Hs) x))]
  simp only [normSq0S, tensor0SComponent, hvec2, hQ] at halg ⊢
  linarith [halg, hcomm]

/-- `HessianEvolutionIdentityStatement`, from the two tensor-calculus children. -/
theorem hessianEvolutionIdentity_of_children
    (h1 : HessianMetricVariationStatement.{u, uE})
    (h2 : HessianLaplacianCommutatorStatement.{u, uE}) :
    HessianEvolutionIdentityStatement.{u, uE} :=
  fun _ _ _ _ _ _ _ _ _ _ => hessianEvolutionIdentityOn_of_children h1 h2

/-- `HessianEvolutionIdentityStatement`, given only the commutator `Δ∇²f - ∇²Δf`. -/
theorem hessianEvolutionIdentity_of_commutator
    (h2 : HessianLaplacianCommutatorStatement.{u, uE}) :
    HessianEvolutionIdentityStatement.{u, uE} :=
  hessianEvolutionIdentity_of_children hessianMetricVariation h2

end Bamler.StdParabolic
