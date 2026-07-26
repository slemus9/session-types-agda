
module Session.Binary.Base where

  data SessionType : Set where
    -- waits the channel to be closed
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
