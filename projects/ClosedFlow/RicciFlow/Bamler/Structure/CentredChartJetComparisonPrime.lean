/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplittingL2Proof
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof

/-! # The chart jet comparison, with regular rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7095–7135).

Add-only primed sibling of `CentredChartJetComparisonStatement`
(`CentredFlatCoreSplittingL2Proof.lean`), which is false as stated (see the docstring of
`CentredChartJetComparisonStatement'`). The primed statement adds the row hypothesis
`∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular`. The parent
`CentredSplittingChartL2DecayStatement` is re-derived over the primed child
(`centredSplittingChartL2Decay_of_children'`): its band `[splittingStart zᵢ δᵢ 1, zᵢ + 100]`
with `δᵢ ≤ 1/100` supplies the regularity.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or `WorkingAssumptionStatement` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.ChartKernelTransfer RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

variable (E) in
/-- **Child: chart jets against Riemannian jets, on regular rows.** As
`CentredChartJetComparisonStatement`, with the added row hypothesis
`∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular`. Under flat window convergence of the
pulled-back metrics on `[-1/8, 1/8]`, for every `R` there are `C ≥ 0` and `εᵢ → 0`,
`εᵢ ≥ 0`, such that eventually, at every `σ ∈ [-1/8, 1/8]`, `x ∈ B(0, R)` and for all smooth
`v, w` (with `g = g(Sᵢ + σ)`, `y = χᵢ x`): `‖D²(v ∘ χᵢ)(x)‖² ≤ C |∇²v|²_g(y) + εᵢ |∇v|²_g(y)`
and `|⟪∇(v ∘ χᵢ), ∇(w ∘ χᵢ)⟫(x) - g(∇v, ∇w)(y)| ≤ εᵢ (|∇v|²_g(y) + |∇w|²_g(y))`.

*Why the unprimed statement is false.* `FlatWindowConverges` bounds the iterated derivatives
of the joint function `(σ, z, v, w) ↦ g(Sᵢ + σ)(dχᵢ v, dχᵢ w)`, and `SolutionFamily.metric`
is unconstrained off the time domain. Take a flat torus row whose time domain avoids
`[Sᵢ - 1/8, Sᵢ + 1/8]`, with `g(Sᵢ + σ)` flat for `σ ≠ 0` and `g(Sᵢ) = e^{2uᵢ} δ` in the
chart, `uᵢ = k⁻¹ sin(k x₁)`, `k = kᵢ → ∞`. The defect is `1_{σ = 0} (e^{2uᵢ} - 1) ⟪v, w⟫`:
its sup is `O(1/k)`, and its Fréchet derivative vanishes everywhere (it is not
differentiable where it is nonzero, and has derivative `0` where it vanishes), so all
iterated derivatives of order `≥ 1` are `0` and the window convergence holds. At `σ = 0`
the Christoffel symbols satisfy `Γ²₁₂(0) = ∂₁uᵢ(0) = 1`, and for `v` with
`v ∘ χᵢ = x₂ + x₁ x₂` near `0` (periodised) the Riemannian Hessian vanishes at `0` while
`‖D²(v ∘ χᵢ)(0)‖ = 1` and `|∇v|_g(χᵢ 0) = 1`: the first inequality forces `1 ≤ εᵢ` for all
large `i`. Regularity on `[Sᵢ - 1, Sᵢ + 1]` makes the joint function smooth near the window,
so that its joint derivatives control the spatial `1`-jets of every slice.

*Why true.* With regularity the order-`0` and order-`1` window bounds give, uniformly in the
slice, `|G_ab - δ_ab| ≤ eᵢ` and `|∂_l G_ab| ≤ eᵢ` with `eᵢ → 0` for `G = χᵢ^* g`. In the
chart `D²(v ∘ χᵢ)_{ab} = ∇²v(∂_a χᵢ, ∂_b χᵢ) + Γ^c_{ab} ∂_c(v ∘ χᵢ)`, and
`Γ^c_{ab} ∂_c(v ∘ χᵢ) = α^l (∂_a G_bl + ∂_b G_al - ∂_l G_ab) / 2` with `dχᵢ α = ∇v`,
`|α|² ≤ 2 |∇v|²`. The chart Gram entry minus the Riemannian one is `(G - δ)(α, ∇(w ∘ χᵢ))`. -/
def CentredChartJetComparisonStatement' : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (S : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  (∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular) →
  CentredChartsRegular X p U χ → FlatWindowConverges X S χ (-1 / 8) (1 / 8) →
  ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), ∀ x ∈ ball (0 : E4) R,
      ∀ v w : (X i).data.M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w →
      ‖iteratedFDeriv ℝ 2 (fun x => v (χ i x)) x‖ ^ 2 ≤
          C * normSq0S ((X i).data.S.base.metric (S i + σ)) (χ i x) 2
            (hessTensorAt ((X i).data.S.base.metric (S i + σ)) v (χ i x)) +
        ε i * ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x)) ∧
      |inner ℝ (gradient (fun x => v (χ i x)) x) (gradient (fun x => w (χ i x)) x) -
          ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
            (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
            (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x))| ≤
        ε i * (((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) v (χ i x)) +
          ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
          (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x))
          (gradientFun ((X i).data.S.base.metric (S i + σ)) w (χ i x)))

/-- **`CentredSplittingChartL2DecayStatement` over the kernel floor and the primed jet
comparison.** The proof of `centredSplittingChartL2Decay_of_children`; the row regularity of
the primed child comes from the parent's band `[splittingStart zᵢ δᵢ 1, zᵢ + 100]`, which
contains `[zᵢ - 1, zᵢ + 1]` since `δᵢ ≤ 1/100`. -/
theorem centredSplittingChartL2Decay_of_children'
    (hfloor : CentredChartKernelFloorStatement.{u} E)
    (hjet : CentredChartJetComparisonStatement'.{u} E) :
    CentredSplittingChartL2DecayStatement.{u} E := by
  intro hdim _ A X _ y _ _ _ z p B δ _ hδ0 hδ hδ1 _ _ hreg hks hXt _ _ hent hrad hsplit _ _
    φ hφ U χ hch hflat η R hη j k
  set η' : ℝ := min η (1 / 16) with hη'def
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 16 := min_le_right _ _
  set W : Set ℝ := Icc (-1 / 8 : ℝ) (-η') with hWdef
  have hWsub : Icc (-1 / 8 : ℝ) (-η) ×ˢ ball (0 : E4) R ⊆ W ×ˢ ball (0 : E4) R :=
    prod_mono (Icc_subset_Icc le_rfl (neg_le_neg (min_le_left _ _))) Subset.rfl
  have hvolW : volume W ≤ ENNReal.ofReal (1 / 8) := by
    rw [hWdef, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the two children
  obtain ⟨c₀, hc₀, hfl⟩ := hfloor hdim A X (fun i => (z i).time) p δ hδ0 hδ hδ1 hreg hks hXt
    hent hrad φ hφ U χ hch hflat η' R hη'
  have hreg1 : ∀ i, Icc ((z (φ i)).time - 1) ((z (φ i)).time + 1) ⊆ (X (φ i)).domain.regular := by
    intro i
    have hs := splittingStart_le_sub_hundred (T := (z (φ i)).time) (hδ0 (φ i)) (hδ1 (φ i))
    exact (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg (φ i))
  obtain ⟨C, hC, ε, hε0, hεt, hjt⟩ := hjet hdim (fun i => X (φ i)) (fun i => (z (φ i)).time)
    (fun i => p (φ i)) U χ hreg1 hch hflat R
  have hell := eventually_chart_elliptic hflat R
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hsmall : ∀ᶠ i in atTop, 2 * δ (φ i) ≤ η' ^ 2 / 32 := by
    filter_upwards [hδφ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < η' ^ 2 / 64))]
      with i hi
    linarith
  -- the chart transfer
  set Cst : ℝ≥0∞ := chartAreaConst E (1 / 2) * (ENNReal.ofReal c₀)⁻¹ with hCstdef
  have hCst : Cst ≠ ⊤ := ENNReal.mul_ne_top (chartAreaConst_ne_top (by norm_num))
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc₀).ne')
  have htr : ∀ᶠ i in atTop, ∀ σ ∈ W, ∀ f : (X (φ i)).data.M → ℝ≥0∞,
      ∫⁻ x in ball (0 : E4) R, f (χ i x) ≤ Cst * ∫⁻ y, f y
        ∂conjugateKernelMeasure (X (φ i)).data.S.base.metric (X (φ i)).kernel (z (φ i)).time
          (p (φ i)) ((z (φ i)).time + σ) := by
    filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : E4) R), hell, hfl] with i hKU hel hfli
      σ hσ f
    have hK : IsCompact (χ i '' closedBall (0 : E4) R) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((hch.2.2 i).1.continuousOn.mono hKU)
    have hlt : (z (φ i)).time + σ < (z (φ i)).time := by linarith [hσ.2]
    rw [conjugateKernelMeasure_of_lt _ _ hlt]
    calc ∫⁻ x in ball (0 : E4) R, f (χ i x)
        ≤ ∫⁻ x in closedBall (0 : E4) R, f (χ i x) := lintegral_mono_set ball_subset_closedBall
      _ ≤ chartAreaConst E (1 / 2) * ∫⁻ y in χ i '' closedBall (0 : E4) R, f y
            ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
              ((X (φ i)).data.S.base.metric ((z (φ i)).time + σ)) :=
          setLIntegral_comp_le_chartAreaConst hdim (by norm_num) _ (χ i) (hch.1 i).1
            (isCompact_closedBall _ _) hKU ((hch.2.2 i).1.of_le (by exact_mod_cast le_top))
            ((hch.2.2 i).2.1.mono hKU)
            (fun x hx v => hel σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx v) f
      _ ≤ chartAreaConst E (1 / 2) * ((ENNReal.ofReal c₀)⁻¹ * ∫⁻ y, f y
            ∂(sliceVolume (X (φ i)).data.S.base.metric ((z (φ i)).time + σ)).withDensity
              fun y => ENNReal.ofReal
                ((X (φ i)).kernel (p (φ i)) (z (φ i)).time y ((z (φ i)).time + σ))) := by
          gcongr
          exact setLIntegral_le_inv_mul_withDensity _ hK hc₀
            (by rintro _ ⟨x, hx, rfl⟩; exact hfli σ hσ x hx) f
      _ = _ := by rw [hCstdef, mul_assoc]
  -- the Gram tolerance
  set b : ℕ → ℝ := fun i => Real.sqrt (9 * (2 * δ (φ i)) / η') * (3 : ℝ) ^ η'⁻¹ with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := ((((hδφ.const_mul 2).const_mul 9).div_const η').sqrt).mul_const
      ((3 : ℝ) ^ η'⁻¹)
    simpa using h
  -- the Hessian bound
  have hHess : ∀ᶠ i in atTop,
      ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal (‖iteratedFDeriv ℝ 2
        (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2‖ ^ 2) ≤
      Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η') +
        Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8) := by
    filter_upwards [hsmall, htr, hjt] with i hi htri hjti
    obtain ⟨hH, hs⟩ := row_conjugate_estimates (X (φ i)) (p (φ i))
      (centredCoords B y (fun i => (z i).time) p φ i) (hδ0 _) hη' hη'1 hi (hreg _) (hks _)
      (hXt _) (hsplit _)
    set Tt := (z (φ i)).time with hTt
    set g := (X (φ i)).data.S.base.metric with hg
    set Yc := centredCoords B y (fun i => (z i).time) p φ i with hYc
    let Hs : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ENNReal.ofReal
      (normSq0S (g s) y 2 (hessTensorAt (g s) (Yc j s) y))
      ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s
    have hpt : ∀ σ ∈ W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
        (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2) ≤
        Cst * ENNReal.ofReal C * Hs (Tt + σ) + Cst * ENNReal.ofReal (ε i * (2 + b i)) := by
      intro σ hσ
      have hsW : Tt + σ ∈ Icc (Tt - 1 / 8) (Tt - η') := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      obtain ⟨hprob, hsm, hhc, hgc, hgb⟩ := hs _ hsW
      have hgb' : ∫ x, ((g (Tt + σ)).inner x (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) x)
          (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) x) - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) (Tt + σ) ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb j j
      calc ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
            (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2)
          ≤ ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) (χ i x) 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ))
                (χ i x)) + ε i * (g (Tt + σ)).inner (χ i x)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) (χ i x))
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) (χ i x))) :=
            setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal
              (hjti σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx _ _ (hsm j) (hsm j)).1
        _ ≤ Cst * ∫⁻ y, ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) y 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ)) y) +
                ε i * (g (Tt + σ)).inner y (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y))
              ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) (Tt + σ) :=
            htri σ hσ fun y => ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) y 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ)) y) +
                ε i * (g (Tt + σ)).inner y (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y))
        _ ≤ Cst * (ENNReal.ofReal C * Hs (Tt + σ) + ENNReal.ofReal (ε i * (2 + b i))) :=
            mul_le_mul_right (lintegral_hess_gram_le _ (hhc j) (hgc j j) hC (hε0 i) hgb') _
        _ = _ := by ring
    have hI : Icc (Tt + -1 / 8) (Tt + -η') = Icc (Tt - 1 / 8) (Tt - η') := by
      congr 1; ring
    have hHs : ∫⁻ σ in W, Hs (Tt + σ) ≤ ENNReal.ofReal (2 * (2 * δ (φ i)) / η') := by
      rw [hWdef, setLIntegral_Icc_comp_add, hI]
      exact hH j
    calc ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal (‖iteratedFDeriv ℝ 2
          (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2‖ ^ 2)
        ≤ ∫⁻ σ in W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
            (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2) :=
          setLIntegral_prod_le_iter W (ball (0 : E4) R) _
      _ ≤ ∫⁻ σ in W, (Cst * ENNReal.ofReal C * Hs (Tt + σ) +
            Cst * ENNReal.ofReal (ε i * (2 + b i))) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = Cst * ENNReal.ofReal C * (∫⁻ σ in W, Hs (Tt + σ)) +
            Cst * ENNReal.ofReal (ε i * (2 + b i)) * volume W := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _
            (ENNReal.mul_ne_top hCst ENNReal.ofReal_ne_top), setLIntegral_const]
      _ ≤ _ := add_le_add (mul_le_mul_right hHs _) (mul_le_mul_right hvolW _)
  -- the Gram bound
  have hGram : ∀ᶠ i in atTop,
      ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
        (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2)
        (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i k (q.1, x)) q.2) -
          (if j = k then 1 else 0)) ^ 2) ≤
      Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) * ENNReal.ofReal (1 / 8) := by
    filter_upwards [hsmall, htr, hjt] with i hi htri hjti
    obtain ⟨-, hs⟩ := row_conjugate_estimates (X (φ i)) (p (φ i))
      (centredCoords B y (fun i => (z i).time) p φ i) (hδ0 _) hη' hη'1 hi (hreg _) (hks _)
      (hXt _) (hsplit _)
    set Tt := (z (φ i)).time with hTt
    set g := (X (φ i)).data.S.base.metric with hg
    set Yc := centredCoords B y (fun i => (z i).time) p φ i with hYc
    have hpt : ∀ σ ∈ W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
        (gradient (fun x => Yc j (Tt + σ) (χ i x)) x)
        (gradient (fun x => Yc k (Tt + σ) (χ i x)) x) - (if j = k then 1 else 0)) ^ 2) ≤
        Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) := by
      intro σ hσ
      have hsW : Tt + σ ∈ Icc (Tt - 1 / 8) (Tt - η') := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      obtain ⟨hprob, hsm, -, hgc, hgb⟩ := hs _ hsW
      set s := Tt + σ with hsdef
      let G : Fin 2 → Fin 2 → (X (φ i)).data.M → ℝ := fun a c x =>
        (g s).inner x (gradientFun (g s) (Yc a s) x) (gradientFun (g s) (Yc c s) x)
      have hjj : ∫ x, (G j j x - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb j j
      have hkk : ∫ x, (G k k x - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb k k
      calc ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
            (gradient (fun x => Yc j s (χ i x)) x)
            (gradient (fun x => Yc k s (χ i x)) x) - (if j = k then 1 else 0)) ^ 2)
          ≤ ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal
              (2 * (G j k (χ i x) - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j (χ i x) - 1) ^ 2 + 4 * (G k k (χ i x) - 1) ^ 2)) :=
            setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal
              (gram_sq_le_of_abs_le
                (hjti σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx _ _ (hsm j) (hsm k)).2)
        _ ≤ Cst * ∫⁻ y, ENNReal.ofReal
              (2 * (G j k y - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j y - 1) ^ 2 + 4 * (G k k y - 1) ^ 2))
              ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s :=
            htri σ hσ fun y => ENNReal.ofReal
              (2 * (G j k y - if j = k then 1 else 0) ^ 2 + 2 * ε i ^ 2 *
                (8 + 4 * (G j j y - 1) ^ 2 + 4 * (G k k y - 1) ^ 2))
        _ ≤ _ := mul_le_mul_right (lintegral_gram_sq_le _ ((hgc j k).sub continuous_const)
              ((hgc j j).sub continuous_const) ((hgc k k).sub continuous_const) (hgb j k) hjj
              hkk) _
    calc ∫⁻ q in W ×ˢ ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
          (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i j (q.1, x)) q.2)
          (gradient (fun x => forwardChartCoord B y (fun i => (z i).time) p φ χ i k (q.1, x))
            q.2) - (if j = k then 1 else 0)) ^ 2)
        ≤ ∫⁻ σ in W, ∫⁻ x in ball (0 : E4) R, ENNReal.ofReal ((inner ℝ
            (gradient (fun x => Yc j (Tt + σ) (χ i x)) x)
            (gradient (fun x => Yc k (Tt + σ) (χ i x)) x) - (if j = k then 1 else 0)) ^ 2) :=
          setLIntegral_prod_le_iter W (ball (0 : E4) R) _
      _ ≤ ∫⁻ _ in W, Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) * volume W :=
          setLIntegral_const _ _
      _ ≤ _ := mul_le_mul_right hvolW _
  -- the limits
  have hr1 : Tendsto (fun i => ENNReal.ofReal (2 * (2 * δ (φ i)) / η')) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((hδφ.const_mul 2).const_mul 2).div_const η')
    simpa using h
  have hr2 : Tendsto (fun i => ENNReal.ofReal (ε i * (2 + b i))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hεt.mul (tendsto_const_nhds.add hb) :
      Tendsto (fun i => ε i * (2 + b i)) atTop (𝓝 (0 * (2 + 0))))
    simpa using h
  have hr3 : Tendsto (fun i => ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun i => 2 * b i) atTop (𝓝 (2 * 0)) := hb.const_mul 2
    have h2 : Tendsto (fun i => 8 + 8 * b i) atTop (𝓝 (8 + 8 * 0)) :=
      (hb.const_mul 8).const_add 8
    have h3 : Tendsto (fun i => 2 * ε i ^ 2) atTop (𝓝 (2 * 0 ^ 2)) := (hεt.pow 2).const_mul 2
    have h4 : Tendsto (fun i => 2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) atTop
        (𝓝 (2 * 0 + 2 * 0 ^ 2 * (8 + 8 * 0))) := h1.add (h3.mul h2)
    have h := ENNReal.tendsto_ofReal h4
    simpa using h
  have hU1 : Tendsto (fun i => Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η') +
      Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η'))
        atTop (𝓝 (Cst * ENNReal.ofReal C * 0)) :=
      ENNReal.Tendsto.const_mul hr1 (Or.inr (ENNReal.mul_ne_top hCst ENNReal.ofReal_ne_top))
    have h2 : Tendsto (fun i => Cst * ENNReal.ofReal (ε i * (2 + b i))) atTop (𝓝 (Cst * 0)) :=
      ENNReal.Tendsto.const_mul hr2 (Or.inr hCst)
    have h3 : Tendsto (fun i => Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8))
        atTop (𝓝 (Cst * 0 * ENNReal.ofReal (1 / 8))) :=
      ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    have h := h1.add h3
    simpa using h
  have hU2 : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) *
      ENNReal.ofReal (1 / 8)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)))
        atTop (𝓝 (Cst * 0)) := ENNReal.Tendsto.const_mul hr3 (Or.inr hCst)
    have h : Tendsto (fun i => Cst * ENNReal.ofReal (2 * b i + 2 * ε i ^ 2 * (8 + 8 * b i)) *
        ENNReal.ofReal (1 / 8)) atTop (𝓝 (Cst * 0 * ENNReal.ofReal (1 / 8))) :=
      ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    simpa using h
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU1
    (Eventually.of_forall fun _ => zero_le) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU2
    (Eventually.of_forall fun _ => zero_le) ?_⟩
  · filter_upwards [hHess] with i hi
    exact (lintegral_mono_set hWsub).trans hi
  · filter_upwards [hGram] with i hi
    exact (lintegral_mono_set hWsub).trans hi
end RicciFlow.Bamler.Structure
