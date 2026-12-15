import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg8extra : Nat := tomaNumero% "datos/P7-8.extra"
noncomputable def pg8M : Mundo := presenta baseL 8 pg8extra

private noncomputable def pg8G : Grupo := tomaGrupo% "datos/P7-8.serie"
private theorem pg8Gf0 : pg8G.t.bien pg8M.n pg8M.w := by decide +kernel
private theorem pg8Gf1 : buscar pg8M pg8G.b pg8G.mascara pg8G.t.a pg8G.d.a pg8G.a := by decide +kernel
private theorem pg8Gf2 : buscar pg8M pg8G.b pg8G.mascara pg8G.t.b pg8G.d.b pg8G.l := by decide +kernel
private theorem pg8Gf3 : buscar pg8M pg8G.b pg8G.mascara pg8G.t.c pg8G.d.c pg8G.c := by decide +kernel
private theorem pg8Gf4 : enlaza pg8M pg8G.t pg8G.d 1 pg8G.u := by decide +kernel
private theorem pg8Gf5 : enlaza pg8M pg8G.t pg8G.d 2 pg8G.v := by decide +kernel
private theorem pg8Gf6 : enlaza pg8M pg8G.t pg8G.d 3 pg8G.w := by decide +kernel
private theorem reglaspg8G : Reglas pg8M pg8G :=
  ⟨pg8Gf0,pg8Gf1,pg8Gf2,pg8Gf3,pg8Gf4,pg8Gf5,pg8Gf6⟩

private noncomputable def pg8F : Placa := tomaPlaca% "datos/P7-8.placa"
private theorem pg8Ff0 : pg8F.normal := by decide +kernel
private theorem pg8Ff1 : sinLetras pg8F.n pg8F.nodos := by decide +kernel
private theorem pg8Ff2 : pg8F.giros := by decide +kernel
private theorem pg8Ff3 : seguidas pg8F.m pg8F.nodos pg8F.cola pg8F.reforzar := by decide +kernel
private theorem pg8Ff4 : presenteEn pg8F.n pg8F.nodos pg8F.pago pg8F.acierto := by decide +kernel
private theorem pg8Ff5 : presenteEn pg8F.n pg8F.nodos pg8F.falta pg8F.fallo := by decide +kernel
private theorem pg8Ff6 : buscar pg8M pg8G.b pg8G.mascara pg8F.idiomas pg8F.destinos pg8F.busqueda := by decide +kernel
private theorem pg8Ff7 : saltos pg8M pg8F.n pg8F.nodos pg8F.falta pg8F.idiomas pg8F.destinos := by decide +kernel
private theorem pg8Ff8 : bordes pg8M.n pg8F.n pg8G.t pg8F.nodos pg8F.pago pg8F.cola := by decide +kernel
private theorem pg8Ff9 : pg8F.publica := by decide +kernel
private theorem listapg8F : Lista pg8M pg8G pg8F :=
  ⟨pg8Ff0,pg8Ff1,pg8Ff2,pg8Ff3,pg8Ff4,pg8Ff5,pg8Ff6,pg8Ff7,pg8Ff8,pg8Ff9⟩

private noncomputable def pg8T : TablaProducto := tomaProducto% "datos/P7-8.prod"
private theorem pg8Tf0 : pg8M.w=28 := by decide +kernel
private theorem pg8Tf1 : acaba pg8M.n pg8T.t := by decide +kernel
private theorem pg8Tf2 : registro pg8M.m pg8T.inicio.cant pg8T.t pg8T.inicio.datos := by decide +kernel
private theorem pg8Tf3 : indica pg8M.m pg8T.lista pg8T.inicio.control := by decide +kernel
private theorem pg8Tf4 : carga pg8M.m pg8T.lista pg8T.t pg8T.v pg8T.completar := by decide +kernel
private theorem pg8Tf5 : buscar pg8M pg8T.b pg8T.mascara pg8T.t.a pg8T.d.x pg8T.da := by decide +kernel
private theorem pg8Tf6 : buscar pg8M pg8T.b pg8T.mascara pg8T.t.b pg8T.d.y pg8T.db := by decide +kernel
private theorem pg8Tf7 : enLetra pg8M pg8T.t pg8T.d 1 pg8T.uno := by decide +kernel
private theorem pg8Tf8 : enLetra pg8M pg8T.t pg8T.d 2 pg8T.dos := by decide +kernel
private theorem pg8Tf9 : enLetra pg8M pg8T.t pg8T.d 3 pg8T.tres := by decide +kernel
private theorem pg8Tf10 : porTres pg8M pg8T.t pg8T.v pg8T.d pg8T.separador := by decide +kernel
private theorem prodpg8T : Probada pg8M pg8T :=
  ⟨pg8Tf0,pg8Tf1,pg8Tf2,pg8Tf3,pg8Tf4,pg8Tf5,pg8Tf6,pg8Tf7,pg8Tf8,pg8Tf9,pg8Tf10⟩

private noncomputable def pg8Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-8-0.ped"
private theorem okpg8Y0 : pg8Y0.todas
    (Testigo.ver columnas pg8F.carta pg8T.inicio sinGiros) := by decide +kernel

private noncomputable def pg8Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-8-1.ped"
private theorem okpg8Y1 : pg8Y1.todas
    (Testigo.ver columnas pg8F.carta pg8T.inicio sinGiros) := by decide +kernel

private noncomputable def pg8Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-8-2.ped"
private theorem okpg8Y2 : pg8Y2.todas
    (Testigo.ver columnas pg8F.carta pg8T.inicio sinGiros) := by decide +kernel

private noncomputable def pg8Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-8-3.ped"
private theorem okpg8Y3 : pg8Y3.todas
    (Testigo.ver columnas pg8F.carta pg8T.inicio sinGiros) := by decide +kernel

private noncomputable def pg8Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-8-4.ped"
private theorem okpg8Y4 : pg8Y4.todas
    (Testigo.ver columnas pg8F.carta pg8T.inicio sinGiros) := by decide +kernel

private noncomputable def pg8Y5 : Coleccion Testigo := tomaTestigos% "datos/P7-8-5.ped"
private theorem okpg8Y5 : pg8Y5.todas
    (Testigo.ver columnas pg8F.carta pg8T.inicio sinGiros) := by decide +kernel

noncomputable def pg8Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg8Y0) (Coleccion.rama (bancoP pg8Y1) (bancoP pg8Y2))) (Coleccion.rama (bancoP pg8Y3) (Coleccion.rama (bancoP pg8Y4) (bancoP pg8Y5))))

theorem pg8Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg8M A 8) :
    Acredita (Excepcion A columnas) pg8Banco := by
  have a := listapg8F.menu reglaspg8G (M:=A) h
  have u := prodpg8T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg8Y0) (acreditar (aceptaP z a u (no_gira _) okpg8Y1) (aceptaP z a u (no_gira _) okpg8Y2))) (acreditar (aceptaP z a u (no_gira _) okpg8Y3) (acreditar (aceptaP z a u (no_gira _) okpg8Y4) (aceptaP z a u (no_gira _) okpg8Y5))))

#print axioms pg8Verificado

end Particion592.Nucleo.Caso7
