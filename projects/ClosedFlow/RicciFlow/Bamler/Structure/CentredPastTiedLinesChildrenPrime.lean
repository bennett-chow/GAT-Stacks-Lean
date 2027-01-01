/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastTiedLinesChildren

/-! # (S2′) over the constructive base change (a′)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (v) and lines 7123–7131;
Bamler II, arXiv:2008.09298v2, Theorem 6.40 (`Thm_change_basepoints`).

Leaf (a) `CentredPastBaseChangeTransportStatement` asks for slice isometries compatible with an
**arbitrary** `𝔽`-limit `(φ ∘ κ, R', C')` of the base rows: that is compatible uniqueness of
`𝔽`-limits, off the source route and unsupported. The replacement (a′)
`CentredPastBaseChangeTransportStatement'` lets the leaf **choose** the base limit, so it can be
built from `C` itself and compatibility holds by construction. The closer
`centredPastTiedLines'_of_children'` proves (S2′) `CentredPastTiedLinesStatement'` over (a′) and
the unchanged leaves (b) `LimitRowTiedSplittingLinesStatement` and (c)
`LimitRowRegularReachStatement`; it takes the base limit from (a′) instead of
`limitRowSubseqSlabLimit`, and applies (b) along the identity subsequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **Leaf (a′): a constructive change of basepoint for the limit rows** (Bamler III lines
7123–7125, `SYNChangeBaseConv`; Bamler II Theorem 6.40, `Thm_change_basepoints`). Let
`(φ, R, C)` be an `𝔽`-limit of the forward rows `h.limitRow` (pole `(pᵢ, zᵢ + 1/2)`). Along every
subsequence `σ` there are a further `κ`, an entropy bound `Y'` for the base rows `h.baseRow`
(pole `(pᵢ, zᵢ)`), **some** `𝔽`-limit `(φ ∘ σ ∘ κ, R', C')` of the base rows, and slice
isometries `ι_t : R_t ≃ᵢ R'_{t'}`, `t' = t + 1/2`, `t < -1/2`, preserving regular parts, such that
row points converging within `C` along `σ ∘ κ ∘ ρ` to a regular `x` converge within `C'` along `ρ`
to `ι x` (same row points, same row time `zᵢ + 1/2 + t = zᵢ + t'`), for every `ρ`.

*Route: build `R'` and `C'` from `C`.* (a′1) A point limit: `centredLimitCentreSubconverge`
(proved) gives, along `σ ∘ κ₀`, the poles `(pᵢ, zᵢ)` converging within `C` to a point `x∞` of
time `-1/2`. (a′2) Change of basepoint: (BP) `fLimitChangeBasepoint` (`FLimitBaseChange.lean`,
proved; `ConvergesWithinOnCompacts.repointed`) turns this into convergence within `C`
truncated to `(-∞, -1/2)` of the pairs with the conjugate kernels `ν_{pᵢ,zᵢ}`; append the top
slice `{x∞}` at `-1/2` (the base rows' slab pairs end with their pole). (a′3) Shift and
transport: the base rows' slab pairs are AE-isometric to the shifted, truncated forward pairs
(K1's proved `centredBaseRowSlabIdentification`, `CentredBaseRowSlabIdentificationStatement`);
`convergesWithinOnCompacts_shift_transport` (shift `t₀ = 1/2`) carries the convergence to the
base rows, defining `R'` and `C'`, with `IsLimitRowSlabLimit` from the H-concentration and
future continuity of `R` (inherited by the truncation and the shift). Compatibility holds by
construction: `C'` embeds the same row points by the same embeddings, shifted. `ι` at every
`t < -1/2` comes from `fLimitUniqueIsometry` / `exists_flowIsometry_restrict_open` (both limits
are H-concentrated and future continuous at every time of the open window); regular parts are
intrinsic (Bamler II Definition 9.11, Theorem 9.12). No compatible uniqueness (G) is used: the
base limit is not arbitrary. Size: 300–450, split as (a′1) point limit and repointing (≤ 100),
(a′2) top slice appended to the truncated limit (≤ 150), (a′3) shift transport with the
compatibility and regular-part clauses (≤ 200).

*Refute note.* Not vacuous: flat `ℝ⁴` rows (static large tori), `R = R'` the flat flow with
Gaussian measures, `C' = C` shifted, `ι = id`; all clauses hold with `κ = id`. Unlike (a), the
compatibility is asked of one constructed base limit, not of every one. Quantifiers: `κ`, `Y'`,
`R'`, `C'`, `ι` after `σ`; `ρ` and the row points afterwards, arbitrary. Times: `t < -1/2`
open, so `R'_0` and `R_{-1/2}` are excluded. Junk: the row points live in `(X i).data.M` for
both families, at the same row time; within-`C'` convergence is along `ρ` on the family
already reindexed by `φ ∘ σ ∘ κ`. -/
def CentredPastBaseChangeTransportStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ (Y' : ℝ) (hent' : h.BaseEntropy Y')
      (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C' : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily (h.baseRow Y' hent') (φ ∘ σ ∘ κ) R' o).flow) (Iic (0 : ℝ))),
      IsLimitRowSlabLimit (h.baseRow Y' hent') (φ ∘ σ ∘ κ) R' C' ∧
      ∃ ι : ∀ (t : R.times) (t' : R'.times), (t' : ℝ) = t + 1 / 2 → (t : ℝ) < -1 / 2 →
          R.flow.Slice t ≃ᵢ R'.flow.Slice t',
        (∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2) (hlt : (t : ℝ) < -1 / 2)
          (x : R.flow.Slice t), (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔
            (⟨t', ι t t' ht hlt x⟩ : R'.flow.SpaceTime) ∈ R'.flow.regularPart) ∧
        ∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2) (hlt : (t : ℝ) < -1 / 2)
          (x : R.flow.Slice t), (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          ∀ ρ : ℕ → ℕ, StrictMono ρ → ∀ xs : ∀ n, (X (φ (σ (κ (ρ n))))).data.M,
            CentredLimitPointsConverge C (σ ∘ κ ∘ ρ) (fun _ => (t : ℝ)) xs ⟨t, x⟩ →
            CentredLimitPointsConverge C' ρ (fun _ => (t' : ℝ)) xs ⟨t', ι t t' ht hlt x⟩

/-- **(S2′) over the leaves (a′), (b), (c).** Leaf (a′) along `κ₁` gives `κ`, an entropy bound
`Y'`, a base limit `(φ ∘ κ₁ ∘ κ, R', C')` and the base change `ι`; leaf (b) along the identity
gives the Theorem 15.50 limit `y'` along `ξb` (with `baseRow_split`). At `x ∈ ℛ_{<-1/2}` with
tail `M`, a reach along `κ₁ ∘ (· + M)` (leaf (c)) restricted to `κ₁ ∘ κ ∘ ξb ∘ (· + M)`
converges within `C` to `x`, within `C'` to `ι x`; the two ties give the same real sequence, so
`y∞(x) = y'(ι x)`. Lines of `y'` through `ι x` pulled back by `ι⁻¹` are the claimed lines. -/
theorem centredPastTiedLines'_of_children'
    (ha' : CentredPastBaseChangeTransportStatement'.{u} E)
    (hb : LimitRowTiedSplittingLinesStatement.{u} E)
    (hc : LimitRowRegularReachStatement.{u} E) :
    CentredPastTiedLinesStatement'.{u} E := by
  intro _ hComp hKer hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁ yinf htie _ _
  obtain ⟨κ, hκ, Y', hent', R', C', hlim', ι, hιreg, hιconv⟩ :=
    ha' hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁
  obtain ⟨ξb, hξb, y', hy'tie, hy'lines⟩ := hb hComp hKer hdim Y' (h.baseRow Y' hent')
    (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
    (h.baseRow_tolerance_tendsto Y' hent') (fun i => h.baseRow_split Y' hent' i)
    (φ ∘ κ₁ ∘ κ) R' C' hlim' id strictMono_id
  have hR' : R'.times = Iic 0 := hlim'.2.1
  -- the identification `y∞ = y' ∘ ι` on `ℛ_{<-1/2}`
  have hid : ∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2)
      (hlt : (t : ℝ) < -1 / 2) (x : R.flow.Slice t),
      (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → ∀ a,
        yinf a ⟨t, x⟩ = y' a ⟨t', ι t t' ht hlt x⟩ := by
    intro t t' ht hlt x hx a
    obtain ⟨M, hlive, hM⟩ := htie ⟨t, x⟩ ⟨hx, hlt⟩
    have hMm : StrictMono (· + M : ℕ → ℕ) := fun _ _ hmn => Nat.add_lt_add_right hmn M
    obtain ⟨xs₀, hxs₀⟩ := hc Y (h.limitRow Y hent) φ R C hlim (κ₁ ∘ (· + M)) (hκ₁.comp hMm)
      ⟨t, x⟩ hx (by change (t : ℝ) < 0; linarith) hlive
    have hθ : StrictMono (κ ∘ ξb) := hκ.comp hξb
    have hθge : ∀ n, M ≤ κ (ξb (n + M)) :=
      fun n => (Nat.le_add_left M n).trans (hθ.id_le (n + M))
    obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℕ → ℕ, ∀ n, ψ n + M = κ (ξb (n + M)) :=
      ⟨fun n => κ (ξb (n + M)) - M, fun n => Nat.sub_add_cancel (hθge n)⟩
    have hψ : StrictMono ψ := by
      intro m n hmn
      have h1 : κ (ξb (m + M)) < κ (ξb (n + M)) := hθ (Nat.add_lt_add_right hmn M)
      have h2 := hψdef m
      have h3 := hψdef n
      omega
    have hψeq : (κ₁ ∘ (· + M)) ∘ ψ = κ₁ ∘ κ ∘ ξb ∘ (· + M) := by
      funext n
      change κ₁ (ψ n + M) = κ₁ (κ (ξb (n + M)))
      rw [hψdef]
    have hQ : ∀ ρ' : ℕ → ℕ, (κ₁ ∘ (· + M)) ∘ ψ = ρ' → ∃ xs : ∀ n, (X (φ (ρ' n))).data.M,
        CentredLimitPointsConverge C ρ' (fun _ => (t : ℝ)) xs ⟨t, x⟩ ∧
        Tendsto (fun n => centredPoleCoords B y (fun i => (z i).time) p (φ (ρ' n)) a
          ((z (φ (ρ' n))).time + 1 / 2 + t) (xs n)) atTop (𝓝 (yinf a ⟨t, x⟩)) := by
      rintro ρ' rfl
      refine ⟨fun n => xs₀ (ψ n), ?_, (hM xs₀ hxs₀ a).comp hψ.tendsto_atTop⟩
      obtain ⟨xs₁, hxs₁, hcv⟩ := hxs₀
      exact ⟨fun k => xs₁ (ψ k), fun k => hxs₁ (ψ k),
        MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hψ hcv⟩
    obtain ⟨xs, hxs, hT₁⟩ := hQ _ hψeq
    have hcv' := hιconv t t' ht hlt x hx (ξb ∘ (· + M)) (hξb.comp hMm) xs hxs
    have hT₂ := hy'tie ⟨t', ι t t' ht hlt x⟩ ((hιreg t t' ht hlt x).1 hx)
      (by change (t' : ℝ) < 0; rw [ht]; linarith) (· + M) hMm xs hcv' a
    refine tendsto_nhds_unique (hT₁.congr fun n => ?_) hT₂
    have htime : ∀ j : ℕ, (z j).time + 1 / 2 + (t : ℝ) = (z j).time + (t' : ℝ) :=
      fun j => by rw [ht]; ring
    change centredPoleCoords B y (fun i => (z i).time) p _ a ((z _).time + 1 / 2 + (t : ℝ))
      (xs n) = _
    rw [htime]
    rfl
  -- the lines, pulled back by `ι⁻¹`
  intro t ht x hx l
  have hlt : (t : ℝ) < -1 / 2 := ht
  let t' : R'.times := ⟨(t : ℝ) + 1 / 2, by rw [hR']; exact mem_Iic.2 (by linarith)⟩
  have htt : (t' : ℝ) = t + 1 / 2 := rfl
  have hx' : (⟨t', ι t t' htt hlt x⟩ : R'.flow.SpaceTime) ∈ R'.flow.regularPart :=
    (hιreg t t' htt hlt x).1 hx
  obtain ⟨γ', hγ0, hγreg, hγlip, hγcal⟩ :=
    hy'lines ⟨t', ι t t' htt hlt x⟩ hx' (by change (t : ℝ) + 1 / 2 < 0; linarith) l
  have hreg : ∀ σ, (⟨t, (ι t t' htt hlt).symm (γ' σ)⟩ : R.flow.SpaceTime) ∈
      R.flow.regularPart := fun σ =>
    (hιreg t t' htt hlt _).2 (by rw [IsometryEquiv.apply_symm_apply]; exact hγreg σ)
  refine ⟨fun σ => (ι t t' htt hlt).symm (γ' σ), ?_, hreg, ?_, fun σ => ?_⟩
  · change (ι t t' htt hlt).symm (γ' 0) = x
    rw [hγ0]
    exact IsometryEquiv.symm_apply_apply _ x
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [IsometryEquiv.dist_eq]
    exact hγlip.dist_le_mul a b
  · change yinf l ⟨t, (ι t t' htt hlt).symm (γ' σ)⟩ = yinf l ⟨t, x⟩ + σ
    rw [hid t t' htt hlt _ (hreg σ) l, hid t t' htt hlt x hx l, IsometryEquiv.apply_symm_apply]
    exact hγcal σ

end RicciFlow.Bamler.Structure
