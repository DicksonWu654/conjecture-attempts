#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

class ResidueSearch {
public:
    explicit ResidueSearch(int limit)
        : forwardSeen(limit), backwardSeen(limit), parent(limit), parentDigit(limit),
          distance(limit), forwardQueue(limit), backwardQueue(limit) {}

    std::string least(int n, bool forwardOnly) {
        int twos = 0;
        int fives = 0;
        while (n % 2 == 0) {
            n /= 2;
            ++twos;
        }
        while (n % 5 == 0) {
            n /= 5;
            ++fives;
        }
        std::string digits = n == 1 ? "1" : shortestPath(n, forwardOnly);
        digits.append(std::max(twos, fives), '0');
        return digits;
    }

private:
    std::string shortestPath(int modulus, bool forwardOnly) {
        ++stamp;
        std::array<int, 10> offset{};
        for (int multiple = 0; multiple < 10; ++multiple) {
            int value = multiple * modulus;
            offset[(10 - value % 10) % 10] = value;
        }

        int forwardStart = 0;
        int forwardEnd = 1;
        int backwardStart = 0;
        int backwardEnd = 1;
        forwardQueue[0] = 1;
        backwardQueue[0] = 0;
        forwardSeen[1] = stamp;
        backwardSeen[0] = stamp;
        distance[0] = 0;
        int meeting = -1;

        while (meeting < 0) {
            assert(forwardStart < forwardEnd && backwardStart < backwardEnd);
            if (forwardOnly || forwardEnd - forwardStart <= backwardEnd - backwardStart) {
                int nextEnd = forwardEnd;
                for (int i = forwardStart; i < forwardEnd && meeting < 0; ++i) {
                    int residue = forwardQueue[i];
                    int next = (10 * residue) % modulus;
                    for (int digit = 0; digit <= 1; ++digit) {
                        if (forwardSeen[next] != stamp) {
                            forwardSeen[next] = stamp;
                            parent[next] = residue;
                            parentDigit[next] = static_cast<char>('0' + digit);
                            forwardQueue[nextEnd++] = next;
                            if (backwardSeen[next] == stamp) {
                                meeting = next;
                                break;
                            }
                        }
                        if (++next == modulus) {
                            next = 0;
                        }
                    }
                }
                forwardStart = forwardEnd;
                forwardEnd = nextEnd;
            } else {
                int nextEnd = backwardEnd;
                bool intersects = false;
                for (int i = backwardStart; i < backwardEnd; ++i) {
                    int residue = backwardQueue[i];
                    for (int digit = 0; digit <= 1; ++digit) {
                        int delta = residue == 0 && digit == 1 ? modulus - 1 : residue - digit;
                        int previous = (delta + offset[delta % 10]) / 10;
                        if (backwardSeen[previous] != stamp) {
                            backwardSeen[previous] = stamp;
                            distance[previous] = distance[residue] + 1;
                            backwardQueue[nextEnd++] = previous;
                            intersects = intersects || forwardSeen[previous] == stamp;
                        }
                    }
                }
                if (intersects) {
                    for (int i = forwardStart; i < forwardEnd; ++i) {
                        int residue = forwardQueue[i];
                        if (backwardSeen[residue] == stamp) {
                            meeting = residue;
                            break;
                        }
                    }
                    assert(meeting >= 0);
                }
                backwardStart = backwardEnd;
                backwardEnd = nextEnd;
            }
        }

        std::string digits;
        for (int residue = meeting; residue != 1; residue = parent[residue]) {
            digits.push_back(parentDigit[residue]);
        }
        digits.push_back('1');
        std::reverse(digits.begin(), digits.end());
        for (int residue = meeting; residue != 0;) {
            int next = (10 * residue) % modulus;
            if (backwardSeen[next] == stamp && distance[next] == distance[residue] - 1) {
                digits.push_back('0');
            } else {
                if (++next == modulus) {
                    next = 0;
                }
                assert(backwardSeen[next] == stamp && distance[next] == distance[residue] - 1);
                digits.push_back('1');
            }
            residue = next;
        }
        return digits;
    }

    int stamp = 0;
    std::vector<int> forwardSeen;
    std::vector<int> backwardSeen;
    std::vector<int> parent;
    std::vector<char> parentDigit;
    std::vector<int> distance;
    std::vector<int> forwardQueue;
    std::vector<int> backwardQueue;
};

bool smaller(const std::string& left, const std::string& right) {
    return left.size() == right.size() ? left < right : left.size() < right.size();
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        throw std::invalid_argument("usage: search MAX_K [FORWARD_CHECK_K]");
    }
    const int maxK = std::stoi(argv[1]);
    const int checkK = argc == 3 ? std::stoi(argv[2]) : 0;
    if (maxK < 1 || maxK > 6 || checkK < 0 || checkK > maxK) {
        throw std::invalid_argument("require 1 <= MAX_K <= 6 and 0 <= FORWARD_CHECK_K <= MAX_K");
    }
    int limit = 1;
    int checkLimit = 1;
    for (int k = 0; k < maxK; ++k) {
        limit *= 10;
        if (k < checkK) {
            checkLimit *= 10;
        }
    }
    ResidueSearch search(limit);
    int k = 1;
    int boundary = 9;
    int maximumN = 0;
    int failures = 0;
    int sameLength = 0;
    std::string maximum = "0";
    std::string reference(9, '1');
    for (int n = 1; n < limit; ++n) {
        std::string digits = search.least(n, false);
        int remainder = 0;
        for (char digit : digits) {
            assert(digit == '0' || digit == '1');
            remainder = (10 * remainder + digit - '0') % n;
        }
        assert(digits.front() == '1' && remainder == 0);
        if (n < checkLimit) {
            assert(digits == search.least(n, true));
        }
        if (n == boundary) {
            std::cout << "k=" << k << " n=0.." << boundary - 1
                      << " maximum_n=" << maximumN << " maximum=" << maximum
                      << " maximum_digits=" << maximum.size() << " reference_n=" << n
                      << " reference=" << digits << " reference_digits=" << digits.size()
                      << " same_digit_length=" << sameLength << " counterexamples=" << failures
                      << std::endl;
            assert(digits == reference);
            ++k;
            boundary = 10 * boundary + 9;
            reference.append(9, '1');
            failures = 0;
            sameLength = 0;
        }
        if (!smaller(digits, reference)) {
            ++failures;
            std::cout << "counterexample k=" << k << " n=" << n << " a(n)=" << digits
                      << " reference=" << reference << std::endl;
        }
        if (digits.size() == reference.size()) {
            ++sameLength;
        }
        if (smaller(maximum, digits)) {
            maximum = digits;
            maximumN = n;
        }
        if (n % 50000 == 0) {
            std::cout << "checked through n=" << n << std::endl;
        }
    }
    std::cout << "forward BFS cross-check n=1.." << checkLimit - 1 << std::endl;
}
