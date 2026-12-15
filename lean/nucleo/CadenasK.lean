import ResolucionK

/-!
# Esquema de deducción desde un banco fijo de cláusulas

La construcción de la prueba de un conflicto usa solo estos dos lemas,
como términos ordinarios que verifica el núcleo.
-/
namespace Particion592.Nucleo

def Sigue (s : Banco) (c : Nat) := ∀ H, Acredita H s → Deducible H c

theorem origen (s : Banco) (i : Nat) : Sigue s (s.en i) := fun _ h => h i

theorem paso (s : Banco) (i a b : Nat) (ha : Sigue s a) (hb : Sigue s b) :
    Sigue s (resolver i a b) :=
  fun H h => resolucion H i a b (ha H h) (hb H h)

theorem concluye {H : Hipotesis} {s : Banco} (d : Sigue s 0) (u : Acredita H s) :
    ∀ v, H v → False := imposible (d H u)

end Particion592.Nucleo
#print axioms Particion592.Nucleo.paso
