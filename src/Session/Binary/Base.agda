
module Session.Binary.Base where

  data SessionType : Set where
    -- waits for the channel to be closed
    end? : SessionType
    -- closes the channel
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
