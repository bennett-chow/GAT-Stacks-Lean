/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TensorBoxLeaves
import RicciFlow.Bamler.Structure.PerelmanBracketChartImmersionJetProof
import RicciFlow.Bamler.Structure.FrameDefectJointContinuity
import RicciFlow.Bamler.Structure.TimeDepForwardToEndProof

/-! # (T-c12) `C²` chart convergence gives convergence of the frame defect, split (J738)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613).

`FrameDefectChartC2TendstoStatement` (`Thm1569TensorBoxLeaves.lean:138`, frozen, generic
Riemannian geometry) is closed here (`frameDefectChartC2Tendsto_of_c1`) over ONE named child,
through the explicit jet formula `frameDefectJet`
(`G^{ia} G^{jc} A_{ij} A_{ac}`, `A_{ij} = Ric_{ij}(J) + ∂ᵢ∂ⱼF - Γᵏᵢⱼ ∂ₖF - κ G_{ij}`,
`Ric = jetRicci`, `Γ = jetChristoffel`):

* (T-c1) `FrameDefectJetNaturalityStatement`: for `φ : ℝ^d → M` smooth with injective
  differential on an open `U ∋ y₀`, `dim M = d`, the frame defect of `(g, f)` at `φ y₀` is
  `ofReal (frameDefectJet κ (j² φ^* g) (j² (f ∘ φ)))` at `y₀`. OPEN.

The continuity of `frameDefectJet` at a jet with invertible value
(`frameDefectJet_continuousAt`) is proved here; (c0) `perelmanBracketChartLocalImmersion` and
(c2) `perelmanBracketChartJetTendsto` are the proved children of the bracket analogue (c12).
The glue is `perelmanBracketChartC2Tendsto_of_children` with `bracketJet` replaced by
`frameDefectJet`.

Consumers: `thm1569TensorLimitPassage_of_frameC1` ((T-2) over (T-c1) alone, with J727's proved
(T-2-C)) and `thm1569_four_coneALE_noCSR_frameC1` (Theorem 15.69 at `Δ = 4` over (T-c1), `hK`,
`hP`, through J732's `thm1569_four_coneALE_noCSR_children_noEnd`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
universe u uE

namespace RicciFlow.Bamler.Structure

/-! ## The jet formula -/

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coordinate tensor `A_{ij} = Ric_{ij}(J) + ∂ᵢ∂ⱼF - Γᵏᵢⱼ ∂ₖF - κ G_{ij}` of a metric
`2`-jet `J` and a scalar `2`-jet `F`, in the basis `chartModelBasis V`. -/
def frameDefectJetTensor (κ : ℝ) (J : MatJet V (Module.finrank ℝ V)) (F : ScalarJet2 V)
    (i j : Fin (Module.finrank ℝ V)) : ℝ :=
  DifferentialGeometry.Analysis.jetRicci (chartModelBasis V) J i j +
    (F.2.2 (chartModelBasis V i) (chartModelBasis V j) -
      ∑ k, DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V) J i j k *
        F.2.1 (chartModelBasis V k)) -
    κ * J.1 i j

/-- The squared norm `|Ric + ∇²f - κ g|²_g = G^{ia} G^{jc} A_{ij} A_{ac}` as a function of a
metric `2`-jet `J` and a scalar `2`-jet `F`. -/
def frameDefectJet (κ : ℝ) (J : MatJet V (Module.finrank ℝ V)) (F : ScalarJet2 V) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ c, (Matrix.of J.1)⁻¹ i a * (Matrix.of J.1)⁻¹ j c *
    frameDefectJetTensor V κ J F i j * frameDefectJetTensor V κ J F a c

variable {V}

/-- `frameDefectJet` is continuous at every jet whose value is an invertible matrix. -/
theorem frameDefectJet_continuousAt (κ : ℝ) {J : MatJet V (Module.finrank ℝ V)}
    (F : ScalarJet2 V) (hJ : (Matrix.of J.1).det ≠ 0) :
    ContinuousAt (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V =>
      frameDefectJet V κ q.1 q.2) (J, F) := by
  have hinv : ∀ i j, ContinuousAt
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => (Matrix.of q.1.1)⁻¹ i j) (J, F) :=
    fun i j => ContinuousAt.comp (g := fun p : MatJet V (Module.finrank ℝ V) =>
      (Matrix.of p.1)⁻¹ i j) (contDiffAt_jetInvGram hJ i j).continuousAt continuousAt_fst
  have hchr : ∀ i j k, ContinuousAt
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V =>
        DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V) q.1 i j k) (J, F) :=
    fun i j k => ContinuousAt.comp (g := fun p : MatJet V (Module.finrank ℝ V) =>
      DifferentialGeometry.Analysis.jetChristoffel (chartModelBasis V) p i j k)
      (DifferentialGeometry.Analysis.contDiffAt_jetChristoffel _ hJ i j k).continuousAt
      continuousAt_fst
  have hric : ∀ i j, ContinuousAt
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V =>
        DifferentialGeometry.Analysis.jetRicci (chartModelBasis V) q.1 i j) (J, F) :=
    fun i j => ContinuousAt.comp (g := fun p : MatJet V (Module.finrank ℝ V) =>
      DifferentialGeometry.Analysis.jetRicci (chartModelBasis V) p i j)
      (DifferentialGeometry.Analysis.contDiffAt_jetRicci _ hJ i j).continuousAt
      continuousAt_fst
  have hval : ∀ i j, Continuous
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => q.1.1 i j) := fun i j =>
    (contDiff_jetVal i j).continuous.comp continuous_fst
  have h1 : ∀ v : V, Continuous
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => q.2.2.1 v) := fun v =>
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).clm_apply continuous_const
  have h2 : ∀ v w : V, Continuous
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V => q.2.2.2 v w) := fun v w =>
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).clm_apply
      continuous_const).clm_apply continuous_const
  have hA : ∀ i j, ContinuousAt
      (fun q : MatJet V (Module.finrank ℝ V) × ScalarJet2 V =>
        frameDefectJetTensor V κ q.1 q.2 i j) (J, F) := by
    intro i j
    unfold frameDefectJetTensor
    exact ((hric i j).add ((h2 _ _).continuousAt.sub (tendsto_finsetSum _ fun k _ =>
      (hchr i j k).mul (h1 _).continuousAt))).sub
      (continuousAt_const.mul (hval i j).continuousAt)
  unfold frameDefectJet
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun c _ =>
      (((hinv i a).mul (hinv j c)).mul (hA i j)).mul (hA a c)

/-! ## The child -/

/-- **(T-c1) Naturality of the frame defect in a local parametrization** (generic).
Let `M` be a manifold modelled on `E`, `dim E = d`, with a metric `g` and a function `f` smooth at
`φ y₀`, and let `φ : ℝ^d → M` be smooth with injective differential on an open `U ∋ y₀`. Then the
frame defect `|Ric + ∇²f - κ g|²_g` at `φ y₀` is `ofReal (frameDefectJet κ J F)`, `J` the `2`-jet
at `y₀` of the coefficients `z ↦ (g(dφ eᵢ, dφ eⱼ))ᵢⱼ` and `F` the `2`-jet of `f ∘ φ`.

*Why true.* `dφ_{y₀}` is invertible (injective, equal dimensions); put `∂ᵢ = dφ(eᵢ)`,
`Gᵢⱼ = g(∂ᵢ, ∂ⱼ) = J.1 i j`. `Ric(∂ᵢ, ∂ⱼ) = jetRicci J i j`
(`ricciTensor_pull_eq_ricciJetFormula`, `ricciJetFormula_apply`, `jet2_coefficientGram_eq`);
`∇²f(∂ᵢ, ∂ⱼ) = ∂ᵢ∂ⱼ(f ∘ φ) - Γᵏᵢⱼ ∂ₖ(f ∘ φ)` with `Γ = jetChristoffel J` (naturality of the
Hessian under the local isometry `(U, φ^* g) → (M, g)`, as (n2a) for `Δ`, and the identity-chart
formula); both are bilinear (`hessFun` is `LinearMap.mk₂`). For any `g`-orthonormal frame
`e_a = ∑ᵢ P_{ia} ∂ᵢ`, `PᵀGP = 1`, so `PPᵀ = G⁻¹` and
`∑_{a,b} A(e_a, e_b)² = tr(PᵀAP PᵀAᵀP) = tr(A G⁻¹ Aᵀ G⁻¹) = G^{ia} G^{jc} A_{ij} A_{ac}`: every
frame gives the same value and frames exist (`thm1569_exists_orthonormalFrame`), so the supremum
is that value.
*Model:* `φ = id`, `M = ℝ^d` Euclidean, `f = |x|²/4`, `κ = 1/2`: both sides `0`.
*Size:* 120–200 lines; next split: (T-c1a) Hessian chart formula in a local parametrization
(as `ricciTensor_pull_eq_ricciJetFormula`, via `localPullMetric`), (T-c1b) the Gram identity
`∑ A(e_a, e_b)² = tr(A G⁻¹ Aᵀ G⁻¹)` for an orthonormal frame (pure linear algebra). -/
def FrameDefectJetNaturalityStatement.{v, w} : Prop :=
  ∀ {d : ℕ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : M → ℝ) (κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → M) (U : Set (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E → IsOpen U → y₀ ∈ U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ φ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, E) φ y)) →
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f (φ y₀) →
    thm1569FrameDefect g f κ (φ y₀) =
      ENNReal.ofReal (frameDefectJet (EuclideanSpace ℝ (Fin d)) κ
        (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients g φ)) y₀)
        (jet2 (f ∘ φ) y₀))

/-! ## The glue -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(T-c12) `FrameDefectChartC2TendstoStatement`** over (T-c1) at the two universe levels of
`N` and of the rows, with the proved (c0) and (c2). -/
theorem frameDefectChartC2Tendsto_of_c1
    (hc1N : FrameDefectJetNaturalityStatement.{u, 0})
    (hc1M : FrameDefectJetNaturalityStatement.{u, uE}) :
    FrameDefectChartC2TendstoStatement.{u} E := by
  intro d N _ _ _ _ _ M _ _ _ _ _ g f gk fk ψ κ c' K U p hd hc' hp hK hKt hKn hU hpU hψ hf hfk hg
    hfc
  obtain ⟨U', hU'o, hpU', hcs, hcinj, hev⟩ :=
    perelmanBracketChartLocalImmersion g gk ψ c' K U p hd hc' hp hK hKt hKn hU hpU hψ hg
  have hJ := perelmanBracketChartJetTendsto g f gk fk ψ c' K U p hd hc' hp hK hKt hKn hU hpU hψ
    hf hfk hg hfc
  have hcp : c'.symm (c' p) = p := c'.left_inv hp
  have hlim := hc1N g f κ c'.symm U' (c' p) finrank_euclideanSpace_fin.symm hU'o hpU' hcs hcinj
    (by rw [hcp]; exact hf)
  rw [hcp] at hlim
  have hk : ∀ᶠ k in atTop,
      ENNReal.ofReal (frameDefectJet (EuclideanSpace ℝ (Fin d)) κ
          (jet2 (coefficientGram (Geometry.pullbackMetricCoefficients (gk k) (ψ k ∘ c'.symm)))
            (c' p)) (jet2 (fk k ∘ ψ k ∘ c'.symm) (c' p))) =
        thm1569FrameDefect (gk k) (fk k) κ (ψ k p) := by
    filter_upwards [hev, hfk] with k hk hfk'
    have e : (ψ k ∘ c'.symm) (c' p) = ψ k p := by simp only [Function.comp_apply, hcp]
    have h := hc1M (gk k) (fk k) κ (ψ k ∘ c'.symm) U' (c' p) hd hU'o hpU' hk.1 hk.2
      (by rw [e]; exact hfk')
    rw [e] at h
    exact h.symm
  have hdet : (Matrix.of (jet2 (coefficientGram
      (Geometry.pullbackMetricCoefficients g c'.symm)) (c' p)).1).det ≠ 0 :=
    ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      Geometry.pullbackMetricCoefficients_pos g (hcinj _ hpU') hv
  rw [hlim]
  exact ((ENNReal.continuous_ofReal.tendsto _).comp
    ((frameDefectJet_continuousAt κ _ hdet).tendsto.comp hJ)).congr' hk

/-! ## Consumers -/

/-- **(T-2) `Thm1569TensorLimitPassageStatement` over (T-c1) alone**: (T-2-box) from
`thm1569TensorChartBox_of_c12` and (T-c12) above; (T-2-C) is J727's proved
`thm1569ChartFrameDefectTimeContinuity` (inside `thm1569TensorLimitPassage_of_chartBox`). -/
theorem thm1569TensorLimitPassage_of_frameC1
    (hc1N : FrameDefectJetNaturalityStatement.{u, 0})
    (hc1M : FrameDefectJetNaturalityStatement.{u, uE}) :
    Thm1569TensorLimitPassageStatement.{u} E :=
  thm1569TensorLimitPassage_of_chartBox
    (thm1569TensorChartBox_of_c12 (frameDefectChartC2Tendsto_of_c1 hc1N hc1M))

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (T-c1), `hK`, `hP`**: J732's
`thm1569_four_coneALE_noCSR_children_noEnd` with `hband` the proved `thm1569RowTensorBand` and
`hpass` (= `hT`'s (T-2)) from `thm1569TensorLimitPassage_of_frameC1`. -/
theorem thm1569_four_coneALE_noCSR_frameC1
    (hc1 : FrameDefectJetNaturalityStatement.{0, 0})
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_noCSR_children_noEnd (fun _ _ => thm1569RowTensorBand _)
    (fun _ _ => thm1569TensorLimitPassage_of_frameC1 hc1 hc1) hK hP

end RicciFlow.Bamler.Structure
