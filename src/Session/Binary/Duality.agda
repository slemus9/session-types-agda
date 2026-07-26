open import Session.Binary.Base
open import Relation.Nullary.Negation.Core

module Session.Binary.Duality where

  {-
    Exercise 2.1.1.a

    Duality is symmetric
  -}
  sym : ∀ {u v} -> u dual v -> v dual u
  sym dual-end? = dual-end!
  sym dual-end! = dual-end?
  sym (dual? t d) = dual! t (sym d)
  sym (dual! t d) = dual? t (sym d)

  {-
    Exercise 2.1.1.b

    Duality is not reflexive
  -}
  not-reflex : ∀ u -> ¬ (u dual u)
  not-reflex end? ()
  not-reflex end! ()
  not-reflex (¿ u then v) ()
  not-reflex (! u then v) ()

  {-
    Exercise 2.1.1.c

    Duality is not transitive, because if it were, end? would be dual to itself
  -}
  not-trans : ¬ (∀ u v t -> u dual v -> v dual t -> u dual t)
  not-trans trans = not-reflex end? (trans end? end! end? dual-end? dual-end!)
