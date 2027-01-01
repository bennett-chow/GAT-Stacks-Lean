/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216ClosurePrimeRowBridge
import RicciFlow.Bamler.Structure.Box218TangentFlowProof

/-! # ConeALE box #10′, Theorem 2.16(e), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.16(e) (l.727–730) and the end of
the proof of Theorem 2.16 (l.7644–7647): "Assertions (e), (f) follow from what we have shown so
far, from Theorems 2.6, 2.8 and from the following claim [Claim 22.10, `Cl_lower_ptwise_K`],
which allows to deduce Gromov–Hausdorff convergence from Gromov–`W_1`-convergence."

The target `bamStruct_thm_2_16e_Statement'` asks for one witness `Wt : Thm216Witness' L` with
(i) every complete proper tangent cone `(X', d', x')` of `(X, d, x)` is a metric cone with vertex
`x'`, and (ii) `FlowTangentCorrespondence` for the slice maps `φ_t = Wt.Sm.slice t`. Both
conjuncts are proved here for **every** witness, so the witness of box #1′
(`bamStruct_thm_2_16_Statement'`) is reused as it is.

The route follows the source and shares two children with box #7 (`Box218TangentFlowProof.lean`):

1. `Box218TFExistsStatement` (shared; Bamler II `𝔽`-compactness, an outside input): a fully
   defined, future continuous, `H_n`-concentrated tangent flow `Q` exists along a subsequence.
2. `Box216eTFRicciFlatStatement` (new): if `Ric ≡ 0` on `ℛ`, every such `Q` is Ricci flat on
   its regular part.
3. `Box218TFStaticConeStatement` (shared; Theorems 2.16, 2.6): a Ricci-flat such `Q` is a static
   cone for `t < 0`.
4. `Box216eTFSliceIsoStatement` (new; Claim 22.10): the static model space of `Q` is isometric to
   the tangent cone `X'`.
5. `Box216eTFConeVertexStatement` (new; Theorem 2.8(b2) with Claim 22.10): the tangent cone is a
   metric cone with vertex at the base point `x'`.

The glue is `box218TangentFlow_of_children` with the time `t` and the point `y` with
`φ_t(y) = x` left free, and the GH convergence of `(X, λ_j d, x)` passed to the subsequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-! ## The new children -/

/-- **Child 2 (blow-ups of a Ricci-flat limit are Ricci flat).** If `Ric ≡ 0` on the regular
part `ℛ` of a noncollapsed `𝔽`-limit, every fully defined, future continuous,
`H_n`-concentrated tangent flow `Q` of `𝒳` at a point `y ∈ 𝒳_t` along scales `λ_k → ∞` is Ricci
flat on the regular part of its restriction to `t < 0` (the Ricci flow spacetime of Bamler II,
Theorem 9.12(a)). The analogue of `Box218TFRicciFlatStatement` with the hypothesis of
Theorem 2.16 in place of that of Theorem 2.18.
*Source:* Theorem 2.16(e) (l.727–728: the tangent cone "is a singular space that arises from a
non-collapsed `𝔽`-limit … in the same way as described in this theorem", i.e. Theorem 2.16
applies to the tangent flow, whose hypothesis is `Ric ≡ 0` on `ℛ'`); l.7644–7646 of the proof;
Addendum 2.7 (l.557–562).
*Why true:* `Ric ≡ 0` is invariant under parabolic rescaling. By Addendum 2.7, `Q` is itself an
`𝔽`-limit of parabolic rescalings of the rows `M_i` (diagonal sequence), and by Theorem 2.5 this
convergence is locally smooth on `ℛ_Q`. On a compact `K ⊂ ℛ_Q` the rescaled rows are, for the
diagonal index chosen large, `C^2`-close to the rescalings by `λ_k` of the smooth limit near
`ℛ ⊂ 𝒳`, where `Ric = 0`; equivalently, the scale-one claim of l.7537–7563
(`∫∫ |Ric|² dν dt → 0` on compact windows) gives, for each fixed `k`, smallness of the rescaled
integral as `i → ∞`, so the diagonal can be chosen with `∫_K |Ric|² → 0`. Smooth convergence on
`K` gives `Ric ≡ 0` on `K`. -/
def Box216eTFRicciFlatStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf), L.regSpacetime.IsRicciFlat →
    ∀ (t : L.limit.times) (y : L.flow.Slice t) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
        Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
        Q.flow.IsHConcentrated (bamlerHn n) →
        ∀ (hconc : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
            (bamlerHn n))
          (hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected)
          (hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial),
          (hconc.regularPartSpacetime hI hIn).IsRicciFlat

/-- **Child 4 (Claim 22.10: the slices of the tangent flow are the tangent cone).** Let `Ric ≡ 0`
on `ℛ`, let `Wt` be an identification of Theorem 2.16 with slice isometries
`φ_t : (𝒳_t, d_t) ≃ (X, d)`, and let `(X', d', x')` be a complete proper pointed
Gromov–Hausdorff limit of `(X, λ_k d, x)`, `λ_k → ∞`. If `φ_t(y) = x` and `Q` is a fully defined,
future continuous, `H_n`-concentrated tangent flow of `𝒳` at `y` along the same scales, then the
model space of any static model of `Q` on `t < 0` is isometric to `X'`.
*Source:* Theorem 2.16(e), second sentence (l.728–729: "the same sequence produces a tangent flow
of `𝒳` at any point in `{x} × (-T_∞, 0)` that is a static cone and whose time-slices are isometric
to `(X', d')`"), deduced at l.7644–7647 from Claim 22.10 (l.7635–7643), "which allows to deduce
Gromov–Hausdorff convergence from Gromov–`W_1`-convergence".
*Why true:* a static model space is isometric to every slice `Q_s`, `s < 0`. The parabolic
blow-ups of `𝒳` at `y` by `λ_k` converge to `Q`, so for almost every `s < 0` the slices
`(𝒳_{t + sλ_k^{-2}}, λ_k d, ν_{y; t + sλ_k^{-2}})` converge to `(Q_s, d_s, ν_s)` in the
Gromov–`W_1` sense. Claim 22.10's Gaussian lower bound `K(y; ·) ≥ c r^{-n} e^{-d²/(10r²)}` on
`D r`-balls, with `r = |s|^{1/2} λ_k^{-1}`, upgrades this to pointed GH convergence on balls of
radius `D`, every `D`. By (a) of Theorem 2.16 these slices are `(X, λ_k d)` via `φ`, with the
point of the same `X`-coordinate `x` (no drift: `∂_𝔱` is the standard field), so the GH limit is
`(X', d')`; complete proper pointed GH limits are unique up to isometry. -/
def Box216eTFSliceIsoStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf), L.regSpacetime.IsRicciFlat →
    ∀ (Wt : Thm216Witness' L) (x : Wt.X) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
        ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) Wt.X)
          (fun _ => ScaledMetric.mk x) x' →
        ∀ (t : L.limit.times) (y : L.flow.Slice t), Wt.Sm.slice t y = x →
        ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
          Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
          Q.flow.IsHConcentrated (bamlerHn n) →
          ∀ (X'' : Type) [MetricSpace X''] [MeasurableSpace X''] [BorelSpace X''],
            StaticModel (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow X'' →
              Nonempty (X'' ≃ᵢ X')

/-- **Child 5 (the tangent cone is a metric cone with vertex at the base point).** In the
setting of child 4, if moreover the tangent flow `Q` has a static cone model on `t < 0`, then the
tangent cone `(X', d', x')` is a metric cone (a Euclidean cone `C(Y)`) with vertex `x'`.
*Source:* Theorem 2.16(e), first sentence (l.727: "every tangent cone `(X', d', x')` at any point
`x` of `(X, d)` is a metric cone"), proved at l.7644–7647 from Theorems 2.6 and 2.8(b2)
(l.549–552, l.572–586: a Ricci-flat tangent flow is a static cone `𝒳''` "with vertex
`x'' ∈ 𝒳''_0`", and `ν_{x'; t} = ν_{x''; t}`) and Claim 22.10.
*Why true:* by Theorem 2.16 applied to `Q` (Addendum 2.7, child 2), the model space `X''` is a
singular space whose regular part is Ricci flat and whose distance is the length metric of
`g_{X''}` (Claims 22.9–22.10 for `Q`). The soliton potential of `Q` (Addendum 2.7,
`Ric + ∇²f = g/2τ` with `Ric = 0`) has `∇²(2τ f) = g` on `ℛ_{X''}`, so `ρ = (4τ f)^{1/2}` is a
distance-from-a-point function whose level sets give a Riemannian cone `dρ² + ρ² g_Z`; passing
to the length completion, `X'' ≅ C(Y)` with tip at the point where `f` vanishes, i.e. the centre
of `ν_{x''; t}`. Under the GH approximations of child 4 the base point `y` (equivalently `x`)
goes to that centre, since `ν_{y; t - r²}` is concentrated within `C r` of the same-coordinate
point (Claim 22.9(a)) and `ν_{x''; s}` is concentrated near the tip; so the isometry `X'' ≃ X'`
sends the tip to `x'`. -/
def Box216eTFConeVertexStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf), L.regSpacetime.IsRicciFlat →
    ∀ (Wt : Thm216Witness' L) (x : Wt.X) (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)],
      Tendsto (fun j => (lam j : ℝ)) atTop atTop →
      ∀ (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X'),
        ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) Wt.X)
          (fun _ => ScaledMetric.mk x) x' →
        ∀ (t : L.limit.times) (y : L.flow.Slice t), Wt.Sm.slice t y = x →
        ∀ Q : MetricFlowPair.{0} (Iic (0 : ℝ)), @IsTangentFlowAlong _ L.flow t y Q lam hlam →
          Q.IsFullyDefinedOn (Iic 0) → Q.flow.IsFutureContinuous →
          Q.flow.IsHConcentrated (bamlerHn n) →
          ∀ (X'' : Type) [MetricSpace X''] [MeasurableSpace X''] [BorelSpace X''],
            StaticConeModel (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow X'' →
              IsMetricCone x'

/-! ## The glue -/

/-- **A static-cone tangent flow along a subsequence** (children 1–3), at any point `y` of a
slice of a Ricci-flat noncollapsed `𝔽`-limit. -/
theorem box216e_staticConeTangentFlow (hex : Box218TFExistsStatement)
    (hric : Box216eTFRicciFlatStatement) (hcone : Box218TFStaticConeStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hRic : L.regSpacetime.IsRicciFlat) (t : L.limit.times) (y : L.flow.Slice t)
    (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)]
    (hlim : Tendsto (fun j => (lam j : ℝ)) atTop atTop) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ Q : MetricFlowPair.{0} (Iic (0 : ℝ)),
      @IsTangentFlowAlong _ L.flow t y Q (lam ∘ g) (fun j => hlam (g j)) ∧
      Q.IsFullyDefinedOn (Iic 0) ∧ Q.flow.IsFutureContinuous ∧
      Q.flow.IsHConcentrated (bamlerHn n) ∧
      ∃ (X'' : Type) (_ : MetricSpace X'') (_ : MeasurableSpace X'') (_ : BorelSpace X''),
        Nonempty (StaticConeModel (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow
          X'') := by
  obtain ⟨g, hg, Q, hQ, hfd, hfc, hconc⟩ := hex L t y lam hlim
  have hlimg : Tendsto (fun j => ((lam ∘ g) j : ℝ)) atTop atTop :=
    hlim.comp hg.tendsto_atTop
  have htimes := restrict_Iio_times_of_fullyDefined hfd
  have hI : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.OrdConnected := by
    rw [htimes]
    exact ordConnected_Iio
  have hIn : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).times.Nontrivial := by
    rw [htimes]
    exact ⟨-1, by norm_num, -2, by norm_num, by norm_num⟩
  have hconc' : (Q.restrict (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ _)).flow.IsHConcentrated
      (bamlerHn n) :=
    hconc.restrict Q.flow inter_subset_right
  have hrf := @hric n _ Y₀ τ₀ Tinf L hRic t y (lam ∘ g) (fun j => hlam (g j)) hlimg Q hQ
    hfd hfc hconc hconc' hI hIn
  obtain ⟨_, X'', _, _, _, hS⟩ := @hcone n _ Y₀ τ₀ Tinf L t y (lam ∘ g)
    (fun j => hlam (g j)) hlimg Q hQ hfd hfc hconc hconc' hI hIn hrf
  exact ⟨g, hg, Q, hQ, hfd, hfc, hconc, X'', _, _, _, hS⟩

/-- **Conjunct (ii) of box #10′ for every witness**: `FlowTangentCorrespondence` for the slice
maps of any identification of Theorem 2.16. -/
theorem box216e_flowTangentCorrespondence (hex : Box218TFExistsStatement)
    (hric : Box216eTFRicciFlatStatement) (hcone : Box218TFStaticConeStatement)
    (hiso : Box216eTFSliceIsoStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hRic : L.regSpacetime.IsRicciFlat) (Wt : Thm216Witness' L) :
    FlowTangentCorrespondence n L.flow Wt.X (fun t y => Wt.Sm.slice t y) := by
  intro x lam hlam hlim X' _ _ _ x' hGH t y hy
  obtain ⟨g, hg, Q, hQ, hfd, hfc, hconc, X'', _, _, _, ⟨S⟩⟩ :=
    box216e_staticConeTangentFlow hex hric hcone L hRic t y lam hlim
  have hlimg : Tendsto (fun j => ((lam ∘ g) j : ℝ)) atTop atTop :=
    hlim.comp hg.tendsto_atTop
  have hGHg : ConeALE.PointedGHConverges
      (X := fun j => ScaledMetric (lam (g j)) Wt.X) (fun _ => ScaledMetric.mk x) x' :=
    GC.MetricGeometry.PointedGHConverges.subsequence hGH hg
  obtain ⟨e⟩ := @hiso n _ Y₀ τ₀ Tinf L hRic Wt x (lam ∘ g) (fun j => hlam (g j)) hlimg
    X' _ _ _ x' hGHg t y hy Q hQ hfd hfc hconc X'' _ _ _ S.toStaticModel
  let _ : MeasurableSpace X' := borel X'
  have _ : BorelSpace X' := ⟨rfl⟩
  exact ⟨g, hg, Q, hQ, hfd, hfc, hconc, borel X', ⟨rfl⟩, ⟨S.transport e⟩⟩

/-- **Conjunct (i) of box #10′ for every witness**: every complete proper tangent cone of the
model space of any identification of Theorem 2.16 is a metric cone with vertex at its base
point. The slice time is any `t ∈ (-T_∞, 0)` and `y = φ_t⁻¹(x)`. -/
theorem box216e_tangentCone_isMetricCone (hex : Box218TFExistsStatement)
    (hric : Box216eTFRicciFlatStatement) (hcone : Box218TFStaticConeStatement)
    (hvert : Box216eTFConeVertexStatement)
    {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hRic : L.regSpacetime.IsRicciFlat) (Wt : Thm216Witness' L) (x : Wt.X)
    (lam : ℕ → ℝ≥0) [hlam : ∀ j, NeZero (lam j)]
    (hlim : Tendsto (fun j => (lam j : ℝ)) atTop atTop)
    (X' : Type) [MetricSpace X'] [CompleteSpace X'] [ProperSpace X'] (x' : X')
    (hGH : ConeALE.PointedGHConverges (X := fun j => ScaledMetric (lam j) Wt.X)
      (fun _ => ScaledMetric.mk x) x') : IsMetricCone x' := by
  obtain ⟨t₀, ht₀⟩ := L.nontrivial.nonempty
  set t : L.limit.times := ⟨t₀, ht₀⟩
  have hy : Wt.Sm.slice t ((Wt.Sm.slice t).symm x) = x := (Wt.Sm.slice t).apply_symm_apply x
  obtain ⟨g, hg, Q, hQ, hfd, hfc, hconc, X'', _, _, _, ⟨S⟩⟩ :=
    box216e_staticConeTangentFlow hex hric hcone L hRic t ((Wt.Sm.slice t).symm x) lam hlim
  have hlimg : Tendsto (fun j => ((lam ∘ g) j : ℝ)) atTop atTop :=
    hlim.comp hg.tendsto_atTop
  have hGHg : ConeALE.PointedGHConverges
      (X := fun j => ScaledMetric (lam (g j)) Wt.X) (fun _ => ScaledMetric.mk x) x' :=
    GC.MetricGeometry.PointedGHConverges.subsequence hGH hg
  exact @hvert n _ Y₀ τ₀ Tinf L hRic Wt x (lam ∘ g) (fun j => hlam (g j)) hlimg
    X' _ _ _ x' hGHg t _ hy Q hQ hfd hfc hconc X'' _ _ _ S

/-- **ConeALE box #10′, `bamStruct_thm_2_16e_Statement'`, from box #1′ and the children.** The
witness is the one of `bamStruct_thm_2_16_Statement'`; both conjuncts hold for every witness. -/
theorem bamStruct_thm_2_16e'_of_children
    (h216 : BamStructBoxes.bamStruct_thm_2_16_Statement')
    (hex : Box218TFExistsStatement) (hric : Box216eTFRicciFlatStatement)
    (hcone : Box218TFStaticConeStatement) (hiso : Box216eTFSliceIsoStatement)
    (hvert : Box216eTFConeVertexStatement) :
    BamStructBoxes.bamStruct_thm_2_16e_Statement' := by
  intro n _ Y₀ τ₀ Tinf L hRic
  obtain ⟨-, ⟨Wt⟩⟩ := h216 L hRic
  refine ⟨Wt, ?_, box216e_flowTangentCorrespondence hex hric hcone hiso L hRic Wt⟩
  intro x lam _ hlim X' _ _ _ x' hGH
  exact box216e_tangentCone_isMetricCone hex hric hcone hvert L hRic Wt x lam hlim X' x' hGH

/-- **ConeALE box #10′ over the children of box #1′ and of (e).** The binders of
`bamStruct_thm_2_16'_of_children_rowBridge` (on route for box #1′) followed by the five children
of (e). -/
theorem bamStruct_thm_2_16e'_of_children_rowBridge
    (hEnergy : ∀ (n : ℕ) [NeZero n], RowBridgeRicciEnergyStatement n)
    (hFinBridge : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRowBridgeFiniteStatement n)
    (h1560Ric : ∀ n : ℕ, Thm1560RicciFlatStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560K : ∀ n : ℕ, Thm1560KernelIdentityStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1527 : ∀ (n : ℕ) [NeZero n], Lem1527Statement.{0, 0} n 4)
    (h1560W : ∀ n : ℕ, Thm1560WorldlineStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (h1560S : ∀ n : ℕ, Thm1560StaticChartStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (h1560X : ∀ n : ℕ, Thm1560CompletionStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{0} n 4)
    (hBridgeStar : Box216BridgeStarStatement) (hFinStar : Box216FiniteStarStatement)
    (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (h229a' : Box216Claim229aStatement') (h229b : Box216VolumeBoundsStatement)
    (h229d : Box216ProductTopologyStatement) (hMink : Box216MinkowskiStatement)
    (hRem : ∀ (n : ℕ) [NeZero n], Box216RemovableHeatStatement n)
    (hExt : Box216RegularExtensionStatement)
    (hLen : Box216LengthSpaceStatement) (h246 : Box216Thm246Statement)
    (hex : Box218TFExistsStatement) (hric : Box216eTFRicciFlatStatement)
    (hcone : Box218TFStaticConeStatement) (hiso : Box216eTFSliceIsoStatement)
    (hvert : Box216eTFConeVertexStatement) :
    BamStructBoxes.bamStruct_thm_2_16e_Statement' :=
  bamStruct_thm_2_16e'_of_children
    (bamStruct_thm_2_16'_of_children_rowBridge hEnergy hFinBridge h1560Ric h1560K h1527 h1560W
      h1560S h1560X hcsr hBridgeStar hFinStar h222' h229a' h229b h229d hMink hRem hExt hLen h246)
    hex hric hcone hiso hvert

end RicciFlow.Bamler.Structure
