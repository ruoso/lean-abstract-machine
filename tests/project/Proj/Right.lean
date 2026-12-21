import Proj.Base

/-! Also builds on `Base`, and gives `Top` some notation. -/

infixl:65 " +++ " => fun a b => Proj.double a + b

theorem Proj.right : 2 +++ 1 = 5 := rfl
