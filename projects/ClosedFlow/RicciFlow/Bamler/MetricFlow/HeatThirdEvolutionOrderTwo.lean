/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionIdentity
import RicciFlow.Geometry.Operator.Hessian.LaplacianCommutatorProof
import RicciFlow.Geometry.Operator.Hessian.ThirdCommutatorLeibniz

/-!
# The time derivative of the Hessian as a tensor field

Along a Ricci flow, for a solution `u` of the heat equation and `B = ∇²u`, at a time regular for
both and at every point,

`∂_t B = ΔB + Q(B)`, `Q(B)_{ij} = 2 R_{kijl} B_{kl} - R_{il} B_{jl} - R_{jl} B_{il}`.

The reaction term is written as a field built from the Ricci identity:
`Q(B)(v, w) = -Σ_k (ricciSwapField B)(e_k, v, e_k, w) - Σ_k (ricciSwapField B)(e_k, w, e_k, v)`
(`hessReactionField`), so that its covariant derivative is controlled by the Leibniz rule.

* `hessReactionField_apply_basis`: the components of `Q(B)`.
* `tensor2_ext_basis`: a 2-tensor is determined by its values on a basis.
* `hessianSec_hasDerivAt_lap_add_reaction`: `∂_t ∇²u = Δ∇²u + Q(∇²u)` at every point and pair of
  vectors.
-/

set_option autoImplicit false

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.RSTensor
open RicciFlow.Geometry.HeatGradient RicciFlow.Geometry.HessianEvolution
open RicciFlow.Geometry.ThirdCommutator
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

section Algebra

/-- Index algebra for the reaction term. -/
theorem hessReaction_index_algebra {ι : Type*} [Fintype ι] (R : ι → ι → ι → ι → ℝ)
    (h Ric : ι → ι → ℝ) (hR1 : ∀ a b c d, R a b c d = -R a b d c)
    (hR2 : ∀ a b c d, R b a c d = -R a b c d) (hR3 : ∀ a b c d, R a b c d = R c d a b)
    (hRic : ∀ p q, Ric p q = ∑ k, R k p q k) (hh : ∀ k l, h k l = h l k) (i j : ι) :
    (-1 : ℝ) * ((∑ k, -(∑ l, R k i k l * h l j + ∑ l, R k i j l * h k l)) +
        ∑ k, -(∑ l, R k j k l * h l i + ∑ l, R k j i l * h k l)) =
      2 * ∑ k, ∑ l, R k i j l * h k l - ∑ l, (Ric i l * h j l + Ric j l * h i l) := by
  have hT : ∀ p l, ∑ k, R k p k l = -Ric p l := by
    intro p l
    rw [hRic, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => hR1 k p k l
  have hA : ∀ p q, ∑ k, ∑ l, R k p k l * h l q = -∑ l, Ric p l * h q l := by
    intro p q
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hT, hh l q]
    ring
  have hB : ∑ k, ∑ l, R k j i l * h k l = ∑ k, ∑ l, R k i j l * h k l := by
    have h1 : ∀ k l, R k j i l * h k l = R l i j k * h l k := by
      intro k l
      rw [hR3 k j i l, hR2 l i k j, hR1 l i k j, hh k l]
      ring
    simp_rw [h1]
    exact Finset.sum_comm
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, hA, hB]
  ring

end Algebra

section Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

/-- The slots `(e, e', v, w) ↦ (e, v, e', w)`. -/
def qSwapPerm1 : Fin (2 + 2) ≃ Fin (2 + 2) where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv := by decide
  right_inv := by decide

/-- The slots `(e, e', v, w) ↦ (e, w, e', v)`. -/
def qSwapPerm2 : Fin (2 + 2) ≃ Fin (2 + 2) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- **The reaction term** `Q(B)(v, w) = -Σ_k RS(e_k, v, e_k, w) - Σ_k RS(e_k, w, e_k, v)`, with
`RS = ricciSwapField g 2 B`. -/
def hessReactionField (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2) : TF 2 :=
  (-1 : ℝ) • (metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) qSwapPerm1
      (ricciSwapField g 2 B)) +
    metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) qSwapPerm2
      (ricciSwapField g 2 B)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem vec2_eq_fun {x : M} (V : Fin 2 → TangentSpace 𝓘(ℝ, E) x) : V = vec2 (V 0) (V 1) := by
  funext p
  fin_cases p <;> rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **A 2-tensor is determined by its values on a basis.** -/
theorem tensor2_ext_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x : M} {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (T T' : Tensor0SSpace 2 𝓘(ℝ, E) x)
    (h : ∀ i j, T (vec2 (b i) (b j)) = T' (vec2 (b i) (b j))) : T = T' := by
  have hexp : ∀ (S : Tensor0SSpace 2 𝓘(ℝ, E) x) (a c : TangentSpace 𝓘(ℝ, E) x),
      S (vec2 a c) = ∑ k, ∑ l, g.inner x a (b k) * (g.inner x c (b l) *
        S (vec2 (b k) (b l))) := by
    intro S a c
    have h0 := tensor_update_eq_sum_basis g b hON S (vec2 a c) 0 a
    have hu0 : ∀ v, Function.update (vec2 a c) 0 v = vec2 v c := by
      intro v; funext r; fin_cases r <;> rfl
    simp only [hu0] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := tensor_update_eq_sum_basis g b hON S (vec2 (b k) c) 1 c
    have hu1 : ∀ v, Function.update (vec2 (b k) c) 1 v = vec2 (b k) v := by
      intro v; funext r; fin_cases r <;> rfl
    simp only [hu1] at h1
    rw [h1, Finset.mul_sum]
  refine tensor0SSpace_ext 2 x fun V => ?_
  rw [vec2_eq_fun V, hexp T, hexp T']
  simp only [h]

/-- The rough Laplacian of a field, in a basis. -/
theorem lapField_eq_metricTrace0S2TensorInBasis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {s : ℕ}
    (A : TF s) (x : M) {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (b : Module.Basis Idx ℝ (TangentSpace 𝓘(ℝ, E) x)) (gInv : Idx → Idx → ℝ)
    (hinv : MetricInverseInBasis g x b gInv) :
    metricTrace0S2TensorInBasis b gInv (covStep g (s + 1) (covStep g s A) x) =
      lapField g s A x := by
  refine tensor0SSpace_ext s x fun v => ?_
  rw [metricTrace0S2TensorInBasis_apply, lapField,
    metricTraceFirstTwoField_apply_basis g _ x b gInv hinv, metricTrace0S2InBasis]
  rfl

/-- **The components of the reaction term.** -/
theorem hessReactionField_apply_basis (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (x : M) {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0) (i j : Fin n) :
    hessReactionField g (hessianSec (metricCov g) (metricCov_smooth g) f hf) x
        (vec2 (b i) (b j)) =
      2 * ∑ k, ∑ l, metricRm04 g x (vec4 (b k) (b i) (b j) (b l)) *
          hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 (b k) (b l)) -
        ∑ l, (metricRicci g x (vec2 (b i) (b l)) *
            hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 (b j) (b l)) +
          metricRicci g x (vec2 (b j) (b l)) *
            hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 (b i) (b l))) := by
  classical
  set B := hessianSec (metricCov g) (metricCov_smooth g) f hf
  have hinv := metricInverseInBasis_of_orthonormal g b hON
  have hRS : ∀ k p q : Fin n, ricciSwapField g 2 B x
      (Fin.cons (b k) (Fin.cons (b p) (vec2 (b k) (b q)))) =
        -(∑ l, metricRm04 g x (vec4 (b k) (b p) (b k) (b l)) * B x (vec2 (b l) (b q)) +
          ∑ l, metricRm04 g x (vec4 (b k) (b p) (b q) (b l)) * B x (vec2 (b k) (b l))) := by
    intro k p q
    rw [ricciSwapField_apply_basis g B x b hON, Fin.sum_univ_two]
    have hu0 : ∀ l, Function.update (vec2 (b k) (b q)) 0 (b l) = vec2 (b l) (b q) := by
      intro l; funext r; fin_cases r <;> rfl
    have hu1 : ∀ l, Function.update (vec2 (b k) (b q)) 1 (b l) = vec2 (b k) (b l) := by
      intro l; funext r; fin_cases r <;> rfl
    simp only [hu0, hu1]
    rfl
  have hP1 : ∀ k, (fun a => (Fin.cons (b k) (Fin.cons (b k) (vec2 (b i) (b j))) :
      Fin (2 + 2) → _) (qSwapPerm1 a)) = Fin.cons (b k) (Fin.cons (b i) (vec2 (b k) (b j))) := by
    intro k; funext a; fin_cases a <;> rfl
  have hP2 : ∀ k, (fun a => (Fin.cons (b k) (Fin.cons (b k) (vec2 (b i) (b j))) :
      Fin (2 + 2) → _) (qSwapPerm2 a)) = Fin.cons (b k) (Fin.cons (b j) (vec2 (b k) (b i))) := by
    intro k; funext a; fin_cases a <;> rfl
  rw [hessReactionField, ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply,
    ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv,
    metricTraceFirstTwoField_apply_basis g _ x b _ hinv, smul_eq_mul]
  simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply]
  simp only [hP1, hP2, hRS]
  have hR1 : ∀ a b' c d : Fin n, metricRm04 g x (vec4 (b a) (b b') (b c) (b d)) =
      -metricRm04 g x (vec4 (b a) (b b') (b d) (b c)) := fun a b' c d =>
    rm04OutputSkewAt_of_leviCivita_realizes g (metricRm04 g)
      (rm04Section_realizes g (metricCov g) (metricCov_smooth g)) _ _ _ _
  have hR2 : ∀ a b' c d : Fin n, metricRm04 g x (vec4 (b b') (b a) (b c) (b d)) =
      -metricRm04 g x (vec4 (b a) (b b') (b c) (b d)) := fun a b' c d =>
    rm04InputSkewAt_of_leviCivita_realizes g (metricRm04 g)
      (rm04Section_realizes g (metricCov g) (metricCov_smooth g)) _ _ _ _
  have hR3 : ∀ a b' c d : Fin n, metricRm04 g x (vec4 (b a) (b b') (b c) (b d)) =
      metricRm04 g x (vec4 (b c) (b d) (b a) (b b')) := fun a b' c d =>
    rm04PairSymmAt_of_leviCivita_realizes g (metricRm04 g)
      (rm04Section_realizes g (metricCov g) (metricCov_smooth g)) _ _ _ _
  exact hessReaction_index_algebra (fun a b' c d => metricRm04 g x (vec4 (b a) (b b') (b c) (b d)))
    (fun k l => B x (vec2 (b k) (b l))) (fun p q => metricRicci g x (vec2 (b p) (b q)))
    hR1 hR2 hR3 (fun p q => metricRicci_eq_sum_basis g x b hON _ _)
    (fun k l => hessianSec_symm g hf x _ _) i j

end Fields


section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The time derivative of the Hessian along a Ricci flow**: `∂_t ∇²u = Δ∇²u + Q(∇²u)` at every
point and pair of vectors, at a time regular for the flow and for the heat solution. -/
theorem hessTensorAt_hasDerivAt_lap_add_reaction {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (hS : IsSolutionOn S) {Du : RealTimeInterval}
    {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u) {t : ℝ} (htD : t ∈ D.regular)
    (htu : t ∈ Du.regular) (hut : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u t)) (y : M)
    (V : Fin 2 → TangentSpace 𝓘(ℝ, E) y) :
    HasDerivAt (fun s => hessTensorAt (S.base.metric s) (u s) y V)
      ((lapField (S.base.metric t) 2
          (hessianSec (metricCov (S.base.metric t)) (metricCov_smooth (S.base.metric t)) (u t)
            hut) +
        hessReactionField (S.base.metric t)
          (hessianSec (metricCov (S.base.metric t)) (metricCov_smooth (S.base.metric t)) (u t)
            hut)) y V) t := by
  classical
  set g := S.base.metric t with hg
  set Hs := hessianSec (metricCov g) (metricCov_smooth g) (u t) hut with hHs
  set Lu : M → ℝ := laplacian (metricCov g) g (u t) with hLu_def
  have hLu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ Lu := contMDiff_laplacian_leviCivita g hut
  set tR : D.RegularTime := ⟨t, htD⟩
  have hmetric : ∀ z v w, HasDerivAt (fun s => (S.base.metric s).inner z v w)
      (((-2 : ℝ) • S.ricci t) z (vec2 v w)) t := by
    intro z v w
    simpa [ContMDiffSection.coe_smul, Tensor0SSpace.smul_apply,
      SolutionOn.ricci, SolutionOn.ricciAt] using metricDerivAt S hS tR z v w
  have hsmooth : ∀ (Y Z : ContMDiffSection 𝓘(ℝ, E) E ∞ (TangentSpace 𝓘(ℝ, E))) (z : M),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 2
        (fun p : ℝ × M => (S.base.metric p.1).inner p.2 (Y p.2) (Z p.2)) (t, z) := by
    intro Y Z z
    simpa using (hS.smoothMetric.pairSmoothAt (x := z)
      (D.regular_isOpen.mem_nhds htD) ![Y, Z]).of_le
        (show (2 : WithTop ℕ∞) ≤ ∞ from by
          change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr le_top)
  have hutime : ∀ z, HasDerivAt (fun s => u s z) (Lu z) t := by
    intro z
    have h := hu.equation t htu z
    simp only [zero_mul, add_zero] at h
    exact h
  set Hdot : Tensor0SSpace 2 𝓘(ℝ, E) y := hessTensorAt g Lu y -
      bilinearCovectorComp (leviCivitaVariation S.base.metric t y)
        (differential1FormFun (I := 𝓘(ℝ, E)) (u t) y) with hHdot
  have hH : HasDerivAt (fun s => hessTensorAt (S.base.metric s) (u s) y V) (Hdot V) t :=
    hessianMetricVariation E M S.base.metric ((-2 : ℝ) • S.ricci t) t hmetric hsmooth
      Du.regular Du.regular_isOpen htu u Lu hu.jointSmooth hLu hutime y V
  suffices hEq : Hdot = (lapField g 2 Hs + hessReactionField g Hs) y by
    rw [← hEq]
    exact hH
  obtain ⟨b, horth⟩ := exists_orthonormal_basis g y
  have hinv : MetricInverseInBasis g y b (identityInvMetric (Idx := Fin _)) :=
    metricInverseInBasis_identity_of_orthonormal g b horth
  refine tensor2_ext_basis g b horth _ _ fun i j => ?_
  have hrepr : ∀ (Z : TangentSpace 𝓘(ℝ, E) y) l, b.repr Z l = g.inner y Z (b l) := by
    intro Z l
    rw [basis_repr_eq_sum_inv_inner g y b identityInvMetric hinv Z l, Finset.sum_eq_single l]
    · simp [identityInvMetric, diagonalInvMetric]
    · intro m _ hm
      simp [identityInvMetric, diagonalInvMetric, Ne.symm hm]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hbil : bilinearCovectorComp (leviCivitaVariation S.base.metric t y)
      (differential1FormFun (I := 𝓘(ℝ, E)) (u t) y) (vec2 (b i) (b j)) =
      ∑ l, (-(totalNabla0SFun 2 (metricCov g) (metricRicci g) y
            (Fin.cons (b i) (vec2 (b j) (b l)))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y (Fin.cons (b j) (vec2 (b i) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y
            (Fin.cons (b l) (vec2 (b i) (b j)))) *
        mvfderiv (I := 𝓘(ℝ, E)) (u t) y (b l) := by
    have happ : bilinearCovectorComp (leviCivitaVariation S.base.metric t y)
        (differential1FormFun (I := 𝓘(ℝ, E)) (u t) y) (vec2 (b i) (b j)) =
        differential1FormFun (I := 𝓘(ℝ, E)) (u t) y
          (fun _ : Fin 1 => leviCivitaVariation S.base.metric t y (b j) (b i)) :=
      bilinearCovectorComp_apply (leviCivitaVariation S.base.metric t y)
        (differential1FormFun (I := 𝓘(ℝ, E)) (u t) y) (vec2 (b i) (b j))
    rw [happ, differential1FormFun_apply_eq_mvfderiv]
    conv_lhs => rw [← b.sum_repr (leviCivitaVariation S.base.metric t y (b j) (b i))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, hrepr]
    have hLV := leviCivita_variation_pair_eq_neg_ricci_cov_deriv S hS tR y (b i) (b j) (b l)
    have hLV' : g.inner y (leviCivitaVariation S.base.metric t y (b j) (b i)) (b l) =
        -totalNabla0SFun 2 (metricCov g) (metricRicci g) y (Fin.cons (b i) (vec2 (b j) (b l))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y (Fin.cons (b j) (vec2 (b i) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y
            (Fin.cons (b l) (vec2 (b i) (b j))) := hLV
    rw [hLV']
  have hc := hessianLaplacianCommutator E M g (u t) hut y _ b horth i j
  rw [← hHs, ← hLu_def] at hc
  rw [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    ← lapField_eq_metricTrace0S2TensorInBasis g Hs y b identityInvMetric hinv, hc,
    hessReactionField_apply_basis g hut y b horth i j, hHdot, sub_apply, hbil]
  have hneg : ∑ l, (-(totalNabla0SFun 2 (metricCov g) (metricRicci g) y
            (Fin.cons (b i) (vec2 (b j) (b l)))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y (Fin.cons (b j) (vec2 (b i) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y
            (Fin.cons (b l) (vec2 (b i) (b j)))) * mvfderiv (I := 𝓘(ℝ, E)) (u t) y (b l) =
        -∑ l, (totalNabla0SFun 2 (metricCov g) (metricRicci g) y
            (Fin.cons (b i) (vec2 (b j) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y (Fin.cons (b j) (vec2 (b i) (b l))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) y
            (Fin.cons (b l) (vec2 (b i) (b j)))) * mvfderiv (I := 𝓘(ℝ, E)) (u t) y (b l) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hc0 : curvCovDeriv g 0 = metricRm04 g := rfl
  rw [hneg, hc0, ← hHs]
  ring

end Flow

end Bamler.StdParabolic
