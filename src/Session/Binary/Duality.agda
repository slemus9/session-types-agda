open import Session.Binary.Base
open import Relation.Nullary.Negation.Core
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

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

  {-
    This is a proof showing that if `t dual u`, there is exactly one session type `u` that fulfills such duality

    Note that in the inductive case we have:
    
    t = ¿ t' then u'

    And thus the type is reduced to:

    ((¿ t' then u') dual u) -> ((¿ t' then u') dual v) -> u ≡ v

    This is why we know that u and v must be of the form: (! t then w) for some Session Type w, because the _dual_ datatype makes enforces this restriction
    (i.e., something of the form (¿ x then y) can only be dual to something of the form (! x then z) and vice versa)

    u = ! t then w1 for some Session type w1
    v = ! t then w2 for some Session type w2

    Then we use the inductive hypothesis to get that w1 ≡ w2 and finally build the equality: 
    
    (! t then w1) ≡ (! t then w2)
                u ≡ v
  -}
  uniqueness : ∀ {u v t} -> t dual u -> t dual v -> u ≡ v
  uniqueness dual-end? dual-end? = refl
  uniqueness dual-end! dual-end! = refl
  uniqueness (dual? t d1) (dual? .t d2) = cong (! t then_) (uniqueness d1 d2)
  uniqueness (dual! t d1) (dual! .t d2) = cong (¿ t then_) (uniqueness d1 d2)

  {-
    Exercise 2.1.3.b
  -}
  duality-dual-of : ∀ u -> u dual (dual-of u)
  duality-dual-of end? = dual-end?
  duality-dual-of end! = dual-end!
  duality-dual-of (¿ t then u) = dual? t (duality-dual-of u)
  duality-dual-of (! t then u) = dual! t (duality-dual-of u)

  apply-dual-of-twice : ∀ u -> dual-of (dual-of u) ≡ u
  apply-dual-of-twice end? = refl
  apply-dual-of-twice end! = refl
  apply-dual-of-twice (¿ t then u) = cong (¿ t then_) (apply-dual-of-twice u)
  apply-dual-of-twice (! t then u) = cong (! t then_) (apply-dual-of-twice u)

  {-
    Exercise 2.1.4
    My dual's dual is myself
  -}
  apply-dual-twice : ∀ {u v t} -> t dual u -> u dual v -> t ≡ v
  apply-dual-twice  d1 d2 = uniqueness (sym d1) d2
