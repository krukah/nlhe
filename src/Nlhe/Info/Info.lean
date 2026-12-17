import Nlhe.Info.Public
import Nlhe.Info.Abstraction

namespace Nlhe

/-- The engine's `NlheInfo<H>`: an info set, the public half (`visible`, the engine's `public()`;
`public` is a Lean keyword) beside the secret bucket. -/
structure
  Info
    (n : Nat)
    (H : Type := Myopic)
  where
    visible : Public n H
    secret  : Abstraction
  deriving DecidableEq

namespace Info

variable
  {n : Nat}
  {H : Type}
  [Hindsight H]

def
  street
    (i : Info n H)
  :
    Street
  :=
    i.secret.street

def
  aggression
    (i : Info n H)
  :
    Nat
  :=
    i.visible.aggression

def
  subgame
    (i : Info n H)
  :
    Subgame
  :=
    i.visible.subgame

def
  hindsight
    (i : Info n H)
  :
    H
  :=
    i.visible.hindsight

def
  choices
    (i : Info n H)
  :
    Path
  :=
    i.visible.choices

def
  bucket
    (i : Info n H)
  :
    Abstraction
  :=
    i.secret

def
  field
    (i : Info n H)
  :
    Field n
  :=
    i.visible.field

instance
  [ToString H]
  :
    ToString (Info n H)
  :=
    ⟨fun i => s!"{i.street}:{i.hindsight}>>{i.bucket}"⟩

end Info
end Nlhe
