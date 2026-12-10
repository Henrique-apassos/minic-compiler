import Automata.Thompson
import Automata.Subset

-- Exemplos executáveis dos autômatos (Thompson e subconjuntos).
-- Fora de `defaultTargets` de propósito: os `#eval` imprimem a cada compilação
-- do módulo e poluiriam o `lake build` do `minic-compiler`.
--
-- Rodar (sempre imprime):        lake lean Exemplos/Automata.lean
-- Rodar via build (usa cache):   lake build Exemplos

-- Thompson
#eval IO.println "\n── Thompson (regexToRawNFA) ──"
#eval IO.println "Exemplo 1: a"
#eval regexToRawNFA (Regex.literal "a")
#eval IO.println "Exemplo 2: ab"
#eval regexToRawNFA (Regex.concat (Regex.literal "a") (Regex.literal "b"))
#eval IO.println "Exemplo 3: a|b"
#eval regexToRawNFA (Regex.union (Regex.literal "a") (Regex.literal "b"))
#eval IO.println "Exemplo 4: a*"
#eval regexToRawNFA (Regex.star (Regex.literal "a"))

-- a(b|c)*
def testeRegexABC : Regex :=
  Regex.concat
    (Regex.literal "a")
    (Regex.star
      (Regex.union
        (Regex.literal "b")
        (Regex.literal "c")
      )
    )

#eval IO.println "Exemplo 5: a(b|c)*"
#eval regexToRawNFA testeRegexABC

-- Subconjuntos: a(b|c)* → DFA com alfabeto explícito
#eval IO.println "\n── Subconjuntos (constructDFA) ──"
#eval IO.println "Exemplo 6: a(b|c)*"
#eval constructDFA (regexToRawNFA testeRegexABC) ["a", "b", "c"]
