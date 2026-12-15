import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s36 : Sector := tomaSector% "datos/U-s36.sec"
private theorem s36f0 : s36.bien maestro := by decide +kernel
private theorem s36f1 : s36.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s36f2 : s36.busca maestro s36.grupo.t.a s36.grupo.d.a s36.grupo.a := by decide +kernel
private theorem s36f3 : s36.busca maestro s36.grupo.t.b s36.grupo.d.b s36.grupo.l := by decide +kernel
private theorem s36f4 : s36.busca maestro s36.grupo.t.c s36.grupo.d.c s36.grupo.c := by decide +kernel
private theorem s36f5 : enlaza maestro s36.grupo.t s36.grupo.d 1 s36.grupo.u := by decide +kernel
private theorem s36f6 : enlaza maestro s36.grupo.t s36.grupo.d 2 s36.grupo.v := by decide +kernel
private theorem s36f7 : enlaza maestro s36.grupo.t s36.grupo.d 3 s36.grupo.w := by decide +kernel
private theorem s36f8 : exporta maestro s36.grupo.k s36.grupo.t s36.grupo.p := by decide +kernel

private theorem control36 : Completa maestro s36 :=
  ⟨s36f0,s36f1,s36f2,s36f3,s36f4,s36f5,s36f6,s36f7,s36f8⟩

noncomputable def bloque36 : Lote := ⟨s36.grupo.k,s36.grupo.p⟩
theorem valida36 : Lote.vale maestro bloque36 := control36.serie
#print axioms valida36

end Particion592.Nucleo.Superior
