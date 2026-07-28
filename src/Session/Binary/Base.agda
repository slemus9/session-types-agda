open import Data.String.Base using (String)

module Session.Binary.Base where

data SessionType : Set where
  -- Waits for the channel to be closed
  end? : SessionType
  -- Closes the channel
  end! : SessionType
  -- Waits for data to be sent through the channel, and then continues the protocol
  ¿_then_ : SessionType -> SessionType -> SessionType
  -- Sends data through the channel and continues the protocol
  !_then_ : SessionType -> SessionType -> SessionType


{-
  The duality relation of Session Types that ensures the communication is successful.
  This means that, if on one end of the channel we are expecting a message, the other end
  should send it with the appropriate datatype
-}
data _dual_ : SessionType -> SessionType -> Set where
  dual-end? : end? dual end!
  dual-end! : end! dual end?
  dual?     : ∀ {u v} t -> u dual v -> (¿ t then u) dual (! t then v)
  dual!     : ∀ {u v} t -> u dual v -> (! t then u) dual (¿ t then v)

{-
  Exercise 2.1.3.a
  Function that returns the unique dual of a session type
-}
dual-of : SessionType -> SessionType
dual-of end? = end!
dual-of end! = end?
dual-of (¿ t then u) = ! t then (dual-of u)
dual-of (! t then u) = ¿ t then (dual-of u)

-----------------
-- Pi calculus --
-----------------

data Process : Set where
  -- Inaction
  Ø : Process
  -- Waits for the channel to be closed
  _¿then_ : String -> Process -> Process
  -- Closes the channel
  _!then_ : String -> Process -> Process
  {-
    The term (c ¿ y then p) means that it'll wait to receive data from the channel c,
    then bind that piece of data to the variable y, and then continue the process as specified by p
  -}
  _¿_then_ : String -> String -> Process -> Process
  {-
    The term (c ! y then p) means that it'll send the data bounded by the variable y over the channel c,
    and then it'll continue the process as specified by p
  -}
  _!_then_ : String -> String -> Process -> Process
  {-
    The term (ν x y p) binds the two variables x and y in the scope of process p
  -}
  ν : String -> String -> Process -> Process
