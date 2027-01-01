import RicciFlow.Bamler.Structure.ConeLimitGenClosing
import RicciFlow.Bamler.Structure.ConeLimitEngineConePrime

/-! Check (Chat C): the unfolded closing types are `SplitConeLimitStatementGen'` at the two
use-site instances. This file is a leaf; nothing imports it. -/

open RicciFlow.Bamler.Structure

universe u uE

example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2) =
      (∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2) := rfl

example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 3) 2 3) =
      (∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3) := rfl

example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2) :
    ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2 := h

example {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3) :
    ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 3) 2 3 := h
