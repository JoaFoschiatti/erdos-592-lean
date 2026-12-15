import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s64 : Sector := tomaSector% "datos/U-s64.sec"
private theorem s64f0 : s64.bien maestro := by decide +kernel
private theorem s64f1 : s64.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s64f2 : s64.busca maestro s64.grupo.t.a s64.grupo.d.a s64.grupo.a := by decide +kernel
private theorem s64f3 : s64.busca maestro s64.grupo.t.b s64.grupo.d.b s64.grupo.l := by decide +kernel
private theorem s64f4 : s64.busca maestro s64.grupo.t.c s64.grupo.d.c s64.grupo.c := by decide +kernel
private theorem s64f5 : enlaza maestro s64.grupo.t s64.grupo.d 1 s64.grupo.u := by decide +kernel
private theorem s64f6 : enlaza maestro s64.grupo.t s64.grupo.d 2 s64.grupo.v := by decide +kernel
private theorem s64f7 : enlaza maestro s64.grupo.t s64.grupo.d 3 s64.grupo.w := by decide +kernel
private theorem s64f8 : exporta maestro s64.grupo.k s64.grupo.t s64.grupo.p := by decide +kernel

private theorem control64 : Completa maestro s64 :=
  ⟨s64f0,s64f1,s64f2,s64f3,s64f4,s64f5,s64f6,s64f7,s64f8⟩

noncomputable def bloque64 : Lote := ⟨s64.grupo.k,s64.grupo.p⟩
theorem valida64 : Lote.vale maestro bloque64 := control64.serie
#print axioms valida64

end Particion592.Nucleo.Superior
