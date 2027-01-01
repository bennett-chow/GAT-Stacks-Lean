/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RowPerelmanWDerivSplit
import RicciFlow.Bamler.Entropy.Perelman
import RicciFlow.Analysis.Entropy.ConjugateEntropySource
import RicciFlow.Geometry.Metric.TensorCoordinates
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity

/-! # Box 2.18, child (Wb-3): Perelman's W derivative on a closed manifold

`RowPerelmanWDerivGenericStatement` (`Box218RowPerelmanWDerivSplit.lean:177`, frozen) is proved
here (`rowPerelmanWDerivGeneric`): for a positive smooth solution `u` of `∂_σ u = Δu - Ru` along a
Ricci flow on a closed manifold,
`d/dσ 𝒲(g_{-σ}, u_σ, σ) = -∫ u · 2σ |Ric + ∇²f - g/(2σ)|² dg_{-σ}`
(Perelman, arXiv:math/0211159, §3.1; Bamler III, arXiv:2009.03243v2, `eq_ddt_2_NN`,
l.1864–1866).

Route: the library identity `densityWEntropy_hasDerivAt` (backward W dissipation with the norm
`normSq0S` of `metricRicciAt + hessianSec - (1/(2σ)) • metricTensor0S`) on a local window
`(-σ', 0)` with reference time `0`, and the identification (Wb-3-id)
`frameSolitonDefect = ofReal (normSq0S …)`: every `g`-orthonormal frame is a basis, in which
`normSq0S` is the sum of squared entries (`normSq0S_two_eq_sum_sq_of_orthonormal`), and an
orthonormal frame exists. No `hessTensorAt` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## (Wb-3-id): the frame supremum is the tensor norm -/

section Frame

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]

omit [T2Space M] in
/-- A `g`-orthonormal family of `n` vectors at `p` is linearly independent. -/
theorem orthonormalFrame_linearIndependent (g : SmoothRiemannianMetric (𝓡 n) M) {p : M}
    {e : Fin n → TangentSpace (𝓡 n) p}
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    LinearIndependent ℝ e := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have h := congrArg (fun v => g.inner p v (e i)) hc
  simpa [map_sum, he] using h

/-- A `g`-orthonormal frame of `n` vectors at `p` as a basis of `T_pM`. -/
def orthonormalFrameBasis (g : SmoothRiemannianMetric (𝓡 n) M) {p : M}
    (e : Fin n → TangentSpace (𝓡 n) p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
  Module.Basis.mk (orthonormalFrame_linearIndependent g he)
    ((orthonormalFrame_linearIndependent g he).span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin]; exact finrank_euclideanSpace_fin.symm)).ge

omit [T2Space M] in
theorem orthonormalFrameBasis_apply (g : SmoothRiemannianMetric (𝓡 n) M) {p : M}
    (e : Fin n → TangentSpace (𝓡 n) p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) (j : Fin n) :
    orthonormalFrameBasis g e he j = e j := by
  simp [orthonormalFrameBasis]

omit [T2Space M] in
/-- Every tangent space carries a `g`-orthonormal frame. -/
theorem exists_orthonormalFrame (g : SmoothRiemannianMetric (𝓡 n) M) (p : M) :
    ∃ e : Fin n → TangentSpace (𝓡 n) p,
      ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0 := by
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := finrank_euclideanSpace_fin
  let cd : InnerProductSpace.Core ℝ (TangentSpace (𝓡 n) p) := g.toRiemannianMetric.toCore p
  have hc : ContinuousAt (fun v : TangentSpace (𝓡 n) p => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt p
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace (𝓡 n) p |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded p
  let nag : NormedAddCommGroup (TangentSpace (𝓡 n) p) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace (𝓡 n) p) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) p) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)).reindex (finCongr hdim)
  exact ⟨fun i => b i, fun i j => (orthonormal_iff_ite.mp b.orthonormal) i j⟩

/-- In a `g`-orthonormal frame, the sum of the squared entries of `Ric + ∇²f - c g` is its
tensor norm `normSq0S`. -/
theorem frameSum_eq_normSq0S (g : SmoothRiemannianMetric (𝓡 n) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) {p : M} (e : Fin n → TangentSpace (𝓡 n) p)
    (he : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0) :
    ∑ j, ∑ k, (ricciTensor g p (e j) (e k) + hessFun g f p (e j) (e k) -
        c * g.inner p (e j) (e k)) ^ 2 =
      normSq0S g p 2 (metricRicciAt g p + hessianSec (metricCov g) (metricCov_smooth g) f hf p -
        c • metricTensor0S g p) := by
  have hON : ∀ j k, g.inner p (orthonormalFrameBasis g e he j) (orthonormalFrameBasis g e he k) =
      if j = k then 1 else 0 := by
    intro j k
    rw [orthonormalFrameBasis_apply, orthonormalFrameBasis_apply, he]
  rw [normSq0S_two_eq_sum_sq_of_orthonormal g (orthonormalFrameBasis g e he) hON]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hv : (fun i : Fin 2 => if i = 0 then orthonormalFrameBasis g e he j
      else orthonormalFrameBasis g e he k) = vec2 (e j) (e k) := by
    funext i
    simp only [orthonormalFrameBasis_apply, vec2]
  rw [hv]
  congr 1
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    metricRicciAt_apply_eq_ricciTensor, hessianSec_metricCov_eq_hessFun, metricTensor0S_apply,
    smul_eq_mul]
  rfl

/-- **(Wb-3-id)** The frame supremum `frameSolitonDefect` is the tensor norm of
`Ric + ∇²f - c g`. -/
theorem frameSolitonDefect_eq_ofReal_normSq0S (g : SmoothRiemannianMetric (𝓡 n) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) (p : M) :
    frameSolitonDefect g f c p = ENNReal.ofReal (normSq0S g p 2
      (metricRicciAt g p + hessianSec (metricCov g) (metricCov_smooth g) f hf p -
        c • metricTensor0S g p)) := by
  obtain ⟨e₀, he₀⟩ := exists_orthonormalFrame g p
  apply le_antisymm
  · exact iSup₂_le fun e he => le_of_eq (by rw [frameSum_eq_normSq0S g hf c e he])
  · exact le_iSup₂_of_le e₀ he₀ (le_of_eq (by rw [frameSum_eq_normSq0S g hf c e₀ he₀]))

/-- The tensor norm of `Ric + ∇²f - c g` is continuous. -/
theorem solitonTensor_normSq0S_continuous (g : SmoothRiemannianMetric (𝓡 n) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : ℝ) :
    Continuous fun x => normSq0S g x 2
      (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
        c • metricTensor0S g x) := by
  have h := normSq0S_cont g
    (metricRicci g + hessianSec (metricCov g) (metricCov_smooth g) f hf - c • metricTensorField g)
  convert h using 3 with x
  ext v
  simp [metricTensorField_apply, metricTensor0S_apply]

end Frame

/-! ## The integral of the defect -/

section Integral

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  [CompactSpace M]

/-- The weighted defect lintegral is the Bochner integral of the tensor norm. -/
theorem lintegral_frameSolitonDefect_toReal (g : SmoothRiemannianMetric (𝓡 n) M)
    {w f : M → ℝ} (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {σ : ℝ} (hσ : 0 < σ) :
    (∫⁻ x, ENNReal.ofReal (w x) * (ENNReal.ofReal (2 * σ) *
        frameSolitonDefect g f (σ⁻¹ / 2) x) ∂riemannianVolumeMeasure (𝓡 n) M g).toReal =
      2 * σ * ∫ x, w x * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
          (1 / (2 * σ)) • metricTensor0S g x) ∂riemannianVolumeMeasure (𝓡 n) M g := by
  have : BorelSpace M := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf M
  have hc : σ⁻¹ / 2 = 1 / (2 * σ) := by field_simp
  have hNc := solitonTensor_normSq0S_continuous g hf (1 / (2 * σ))
  have h1 : ∀ x, ENNReal.ofReal (w x) * (ENNReal.ofReal (2 * σ) *
      frameSolitonDefect g f (σ⁻¹ / 2) x) = ENNReal.ofReal (2 * σ * (w x * normSq0S g x 2
        (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
          (1 / (2 * σ)) • metricTensor0S g x))) := by
    intro x
    rw [frameSolitonDefect_eq_ofReal_normSq0S g hf, hc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hw0 x)]
    congr 1
    ring
  simp_rw [h1]
  rw [← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => mul_nonneg (by positivity) (mul_nonneg (hw0 x)
      (normSq0S_nonneg g x 2 _)))
    ((continuous_const.mul (hw.mul hNc)).aestronglyMeasurable), integral_const_mul]

end Integral

/-! ## The proof -/

/-- **(Wb-3) Perelman's W derivative on a closed manifold.** -/
theorem rowPerelmanWDerivGeneric : RowPerelmanWDerivGenericStatement := by
  intro n M _ _ _ _ _ g T hflow u hu hpos heq σ hσ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (box218RowTau_isOpen T) σ hσ
  have hσ'mem : σ + ε / 2 ∈ box218RowTau T := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith)
  set σ' := σ + ε / 2 with hσ'
  have hσσ' : σ < σ' := by linarith
  have hsub : Ioo 0 σ' ⊆ box218RowTau T := fun r hr =>
    ⟨hr.1, (ENNReal.ofReal_le_ofReal hr.2.le).trans_lt hσ'mem.2⟩
  have hcar : Ioo (-σ') 0 ⊆ limitTimes T := fun t ht =>
    ⟨ht.2, (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt hσ'mem.2⟩
  have hD : -σ ∈ Ioo (-σ') 0 := ⟨by linarith, by linarith [hσ.1]⟩
  let D := RealTimeInterval.openInterval (-σ') 0 (-σ) hD
  let S : SolutionOn (I := 𝓡 n) (M := M) D := { base := { metric := g } }
  have hS : IsSolutionOn S :=
    RicciFlow.Geometry.Flow.IsRicciFlowOn.isSolutionOn_of_ordConnected (S := S)
      (hflow.mono hcar) ordConnected_Ioo (a := -σ) (b := -σ / 2) (by linarith [hσ.1])
      (Icc_subset_Ioo (by linarith) (by linarith [hσ.1]))
  have hσ0 : σ ∈ Ioo 0 (0 - -σ') := ⟨hσ.1, by linarith⟩
  have hU := RicciFlow.Analysis.Entropy.isHeatPotOn_of_conjugate_equation S (a := -σ')
    (T := 0) hσ0 u
    (hu.mono (prod_mono (fun r hr => hsub ⟨hr.1, by linarith [hr.2]⟩) subset_rfl))
    (fun τ hτ x => by
      change HasDerivAt _ (laplacian (LeviCivita (g (0 - τ))) (g (0 - τ)) (u τ) x -
        metricScalarAt (g (0 - τ)) x * u τ x) τ
      rw [zero_sub]
      exact heq τ (hsub ⟨hτ.1, by linarith [hτ.2]⟩) x)
  have hW := densityWEntropy_hasDerivAt S hS 0 u hU
    (fun r hr x => hpos r (hsub ⟨hr.2, by linarith [hr.1.2]⟩) x) hσ0 hσ.1
    (show (0 : ℝ) - σ ∈ Ioo (-σ') 0 from ⟨by linarith, by linarith [hσ.1]⟩)
  dsimp only at hW
  have hfun : (fun r => densityWEntropy ((reverseFamily (flowG S) 0).metric r) r (u r)) =
      fun s => densityWEntropy (g (-s)) s (u s) := by
    funext r
    change densityWEntropy (g (0 - r)) r (u r) = _
    rw [zero_sub]
  have hgσ : (reverseFamily (flowG S) 0).metric σ = g (-σ) := by
    change g (0 - σ) = g (-σ)
    rw [zero_sub]
  rw [hfun, hgσ] at hW
  refine hW.congr_deriv ?_
  have hpot : perelmanPotential n σ (u σ) =
      perelmanPotential (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) σ (u σ) := by
    rw [finrank_euclideanSpace_fin]
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u σ) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hσ, mem_univ x⟩)
  rw [hpot, lintegral_frameSolitonDefect_toReal (g (-σ)) hus.continuous
    (fun x => (hpos σ hσ x).le)
    (perelmanPotential_contMDiff (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) hσ.1 hus
      (hpos σ hσ)) hσ.1]
  ring

end RicciFlow.Bamler.Structure
